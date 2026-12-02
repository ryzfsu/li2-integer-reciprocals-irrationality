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

def q11EdgeS005G023082F03U : Rat := ((120681147180510797350341 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082F03LogArgument : Rat := ((15277407615345211137702495902309875386292816281 : Rat) / 1037505046134888753246295861253029182025000000)
def q11EdgeS005G023082F03AtanArgument : Rat := ((40227049060170265783447 : Rat) / 8903609321450000000000)
theorem q11EdgeS005G023082F03U_exact : q11EdgeS005G023082X + frequencyEdge 3 = q11EdgeS005G023082F03U := by
  have hBridge1 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7945009162782040192841 : Int) * 2 + (7 : Int) * 32210325147922502045000) * (32210325147922502045000 : Int) = (120681147180510797350341 : Int) * 32210325147922502045000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082X + frequencyEdge 3) = N3.frac (120681147180510797350341) (32210325147922502045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082F03U = N3.frac (120681147180510797350341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (120681147180510797350341 : Int) * 32210325147922502045000 = (120681147180510797350341 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G023082X + frequencyEdge 3) = q11EdgeS005G023082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G023082F03LogArgument_exact : q11EdgeS005G023082F03U ^ 2 + q11EdgeS005G023082Y ^ 2 = q11EdgeS005G023082F03LogArgument := by
  have hBridge1 : q11EdgeS005G023082F03U = N3.frac (120681147180510797350341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (120681147180510797350341 : Int) * (120681147180510797350341 : Int) * (1037505046134888753246295861253029182025000000 : Int) = (14563939284804109172831573402309875386292816281 : Int) * 32210325147922502045000 * 32210325147922502045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F03U * q11EdgeS005G023082F03U) = N3.frac (14563939284804109172831573402309875386292816281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03U ^ 2) = (q11EdgeS005G023082F03U * q11EdgeS005G023082F03U) := pow_two q11EdgeS005G023082F03U
  have hBridge8 : (q11EdgeS005G023082F03U ^ 2) = N3.frac (14563939284804109172831573402309875386292816281) (1037505046134888753246295861253029182025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14563939284804109172831573402309875386292816281 : Int) * 41500201845395550129851834450121167281 + (28538733221644078594836900000000000000 : Int) * 1037505046134888753246295861253029182025000000) * (1037505046134888753246295861253029182025000000 : Int) = (15277407615345211137702495902309875386292816281 : Int) * 1037505046134888753246295861253029182025000000 * 41500201845395550129851834450121167281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G023082F03U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = N3.frac (15277407615345211137702495902309875386292816281) (1037505046134888753246295861253029182025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082F03LogArgument = N3.frac (15277407615345211137702495902309875386292816281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15277407615345211137702495902309875386292816281 : Int) * 1037505046134888753246295861253029182025000000 = (15277407615345211137702495902309875386292816281 : Int) * 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G023082F03U ^ 2) + (q11EdgeS005G023082Y ^ 2)) = q11EdgeS005G023082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G023082F03AtanArgument_exact : q11EdgeS005G023082F03U / q11EdgeS005G023082Y = q11EdgeS005G023082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G023082F03U = N3.frac (120681147180510797350341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5342165592870000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (120681147180510797350341 : Int) * 6442065029584500409 * (8903609321450000000000 : Int) = (40227049060170265783447 : Int) * 32210325147922502045000 * (5342165592870000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F03U / q11EdgeS005G023082Y) = N3.frac (40227049060170265783447) (8903609321450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G023082F03AtanArgument = N3.frac (40227049060170265783447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (40227049060170265783447 : Int) * 8903609321450000000000 = (40227049060170265783447 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082F03U / q11EdgeS005G023082Y) = q11EdgeS005G023082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G023082F03LogK : Int := 4
def q11EdgeS005G023082F03LogDown : Rat := ((126487994097 : Rat) / 137438953472)
def q11EdgeS005G023082F03LogUp : Rat := ((1011903952777 : Rat) / 1099511627776)
def q11EdgeS005G023082F03LogY : Rat := ((-10950959375 : Rat) / 263926947569)
theorem q11EdgeS005G023082F03LogK_exact : logRed q11EdgeS005G023082F03LogArgument = q11EdgeS005G023082F03LogK := by
  have hBridge1 : q11EdgeS005G023082F03LogArgument = N3.frac (15277407615345211137702495902309875386292816281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1037505046134888753246295861253029182025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-358998777024428890356163370317589780173169879 : Int) * 15277407615345211137702495902309875386292816281 + (5286307445390066976328113879408931208712382318 : Int) * 1037505046134888753246295861253029182025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G023082F03LogArgument.num = (15277407615345211137702495902309875386292816281 : Int) ∧ q11EdgeS005G023082F03LogArgument.den = (1037505046134888753246295861253029182025000000 : Nat) := N3.canonical hInt2 (-358998777024428890356163370317589780173169879) (5286307445390066976328113879408931208712382318) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 15277407615345211137702495902309875386292816281 := by decide +kernel
  have hInt6 : (15277407615345211137702495902309875386292816281 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 15277407615345211137702495902309875386292816281 = 153 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1037505046134888753246295861253029182025000000 := by decide +kernel
  have hInt9 : (1037505046134888753246295861253029182025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1037505046134888753246295861253029182025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (16600080738158220051940733780048466912400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15277407615345211137702495902309875386292816281 : Int) * 1 * (16600080738158220051940733780048466912400000000 : Int) = (15277407615345211137702495902309875386292816281 : Int) * 1037505046134888753246295861253029182025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F03LogArgument / pow2z (4 : Int)) = N3.frac (15277407615345211137702495902309875386292816281) (16600080738158220051940733780048466912400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16600080738158220051940733780048466912400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (15277407615345211137702495902309875386292816281 : Int) * 3 ≤ (4 : Int) * 16600080738158220051940733780048466912400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G023082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (16600080738158220051940733780048466912400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 16600080738158220051940733780048466912400000000 ≤ (15277407615345211137702495902309875386292816281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G023082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (153 : Int) - 149 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G023082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G023082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15277407615345211137702495902309875386292816281 : Int) - (Nat.log2 1037505046134888753246295861253029182025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G023082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G023082F03LogDown_exact : rdn (q11EdgeS005G023082F03LogArgument / pow2z q11EdgeS005G023082F03LogK) = q11EdgeS005G023082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G023082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G023082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F03LogArgument = N3.frac (15277407615345211137702495902309875386292816281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16600080738158220051940733780048466912400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15277407615345211137702495902309875386292816281 : Int) * 1 * (16600080738158220051940733780048466912400000000 : Int) = (15277407615345211137702495902309875386292816281 : Int) * 1037505046134888753246295861253029182025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F03LogArgument / pow2z q11EdgeS005G023082F03LogK) = N3.frac (15277407615345211137702495902309875386292816281) (16600080738158220051940733780048466912400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16600080738158220051940733780048466912400000000 : Nat) := by decide +kernel
  have hInt17 : (1011903952776 : Int) * 16600080738158220051940733780048466912400000000 ≤ (15277407615345211137702495902309875386292816281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (15277407615345211137702495902309875386292816281 : Int) * 1099511627776 < ((1011903952776 : Int)+1) * 16600080738158220051940733780048466912400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G023082F03LogArgument / pow2z q11EdgeS005G023082F03LogK)) = N3.frac (1011903952776) 1099511627776 := root129_rdn_cert (1011903952776 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082F03LogDown = N3.frac (126487994097) (137438953472) := by simp only [q11EdgeS005G023082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1011903952776 : Int) * 137438953472 = (126487994097 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G023082F03LogArgument / pow2z q11EdgeS005G023082F03LogK)) = q11EdgeS005G023082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082F03LogUp_exact : rup (q11EdgeS005G023082F03LogArgument / pow2z q11EdgeS005G023082F03LogK) = q11EdgeS005G023082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G023082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G023082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G023082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F03LogArgument = N3.frac (15277407615345211137702495902309875386292816281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1037505046134888753246295861253029182025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16600080738158220051940733780048466912400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15277407615345211137702495902309875386292816281 : Int) * 1 * (16600080738158220051940733780048466912400000000 : Int) = (15277407615345211137702495902309875386292816281 : Int) * 1037505046134888753246295861253029182025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F03LogArgument / pow2z q11EdgeS005G023082F03LogK) = N3.frac (15277407615345211137702495902309875386292816281) (16600080738158220051940733780048466912400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16600080738158220051940733780048466912400000000 : Nat) := by decide +kernel
  have hInt17 : ((1011903952777 : Int)-1) * 16600080738158220051940733780048466912400000000 < (15277407615345211137702495902309875386292816281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (15277407615345211137702495902309875386292816281 : Int) * 1099511627776 ≤ (1011903952777 : Int) * 16600080738158220051940733780048466912400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G023082F03LogArgument / pow2z q11EdgeS005G023082F03LogK)) = N3.frac (1011903952777) 1099511627776 := root129_rup_cert (1011903952777 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G023082F03LogUp = N3.frac (1011903952777) (1099511627776) := by simp only [q11EdgeS005G023082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1011903952777 : Int) * 1099511627776 = (1011903952777 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G023082F03LogArgument / pow2z q11EdgeS005G023082F03LogK)) = q11EdgeS005G023082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G023082F03LogY_exact : logCoordinate q11EdgeS005G023082F03LogDown = q11EdgeS005G023082F03LogY := by
  have hBridge1 : q11EdgeS005G023082F03LogDown = N3.frac (126487994097) (137438953472) := by simp only [q11EdgeS005G023082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((126487994097 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-10950959375 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G023082F03LogDown - (1 : Rat)) = N3.frac (-10950959375) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((126487994097 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (263926947569 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G023082F03LogDown + (1 : Rat)) = N3.frac (263926947569) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-10950959375 : Int) * 137438953472 * (263926947569 : Int) = (-10950959375 : Int) * 137438953472 * (263926947569 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G023082F03LogDown - (1 : Rat)) / (q11EdgeS005G023082F03LogDown + (1 : Rat))) = N3.frac (-10950959375) (263926947569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G023082F03LogDown = ((q11EdgeS005G023082F03LogDown - (1 : Rat)) / (q11EdgeS005G023082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G023082F03LogDown = N3.frac (-10950959375) (263926947569) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-10950959375 : Int) * 263926947569 = (-10950959375 : Int) * 263926947569 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G023082F03LogDown = q11EdgeS005G023082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G023082F03LogH0 : Rat := ((1137155877382179871558149017213367631873985802483976880137725104457656657291691773446325623957758927904202645506601468 : Rat) / 1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093)
def q11EdgeS005G023082F03LogH1 : Rat := ((5444158913460892455140965693822868952301362934158790812077096207324058939746983742349464736071 : Rat) / 16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213)
def q11EdgeS005G023082F03LogH2 : Rat := ((234514713410246314912941338939938292129565118659150190676875337401607008 : Rat) / 1171131463507357752645424828907298318852538798942209975173940341549050665)
def q11EdgeS005G023082F03LogH3 : Rat := ((481007778724273484727509128158854723491387122479 : Rat) / 3362545537752270860640706525887200453363577044853)
def q11EdgeS005G023082F03LogH4 : Rat := ((767311081785082528622996 : Rat) / 6896085931655877825966339)
def q11EdgeS005G023082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082F03LogP1 : Rat := ((119923511232900390625 : Rat) / 69657433653089675009761)
def q11EdgeS005G023082F03LogP2 : Rat := ((14381648546427586168285560703277587890625 : Rat) / 4852158063134589986494526011381241635445277121)
def q11EdgeS005G023082F03LogP3 : Rat := ((1724697791005134204850289557010231621795333921909332275390625 : Rat) / 337988878357101804515274120896767191588034285409007207842407024978081)
def q11EdgeS005G023082F03LogP4 : Rat := ((206831814912962702107010320733482846480961719170627484345459379255771636962890625 : Rat) / 23543437869642015745355065447438039430895646236546187080516104003472378242474537384486048641)
def q11EdgeS005G023082F03LogP5 : Rat := ((24803997479035857135626489072373572458005615481690547016315717798651263592546456493437290191650390625 : Rat) / 1639975461370227632664019459139928421670421156107183440392410965861297482762719911098492872879336061394849995784801)
def q11EdgeS005G023082F03LogP6 : Rat := ((2974582470297989584527698129431274821830032387676535867836431098369309518237788882155658853889690362848341464996337890625 : Rat) / 114236481893091760607307366756734446343108236135981822596933539718972384421074008638704197278160381171909941610747887791955185838530442561)
theorem q11EdgeS005G023082F03LogH6_exact : hsum (q11EdgeS005G023082F03LogY ^ 2) 6 0 = q11EdgeS005G023082F03LogH6 := by
  have hBridge1 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge8 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G023082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G023082F03LogH5_exact : hsum (q11EdgeS005G023082F03LogY ^ 2) 5 1 = q11EdgeS005G023082F03LogH5 := by
  have hBridge1 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge8 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (119923511232900390625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 69657433653089675009761 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH6)) = q11EdgeS005G023082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F03LogY ^ 2) 5 0 q11EdgeS005G023082F03LogH6 q11EdgeS005G023082F03LogH5 q11EdgeS005G023082F03LogH6_exact hBridge32
theorem q11EdgeS005G023082F03LogH4_exact : hsum (q11EdgeS005G023082F03LogY ^ 2) 4 2 = q11EdgeS005G023082F03LogH4 := by
  have hBridge1 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge8 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F03LogH4 = N3.frac (767311081785082528622996) (6896085931655877825966339) := by simp only [q11EdgeS005G023082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (766231770183986425107371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (119923511232900390625 : Int) * (1 : Int) * (766231770183986425107371 : Int) = (119923511232900390625 : Int) * 69657433653089675009761 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH5) = N3.frac (119923511232900390625) (766231770183986425107371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (766231770183986425107371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6896085931655877825966339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 766231770183986425107371 + (119923511232900390625 : Int) * 9) * (6896085931655877825966339 : Int) = (767311081785082528622996 : Int) * 9 * 766231770183986425107371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH5)) = N3.frac (767311081785082528622996) (6896085931655877825966339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6896085931655877825966339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6896085931655877825966339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (767311081785082528622996 : Int) * 6896085931655877825966339 = (767311081785082528622996 : Int) * 6896085931655877825966339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH5)) = q11EdgeS005G023082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F03LogY ^ 2) 4 1 q11EdgeS005G023082F03LogH5 q11EdgeS005G023082F03LogH4 q11EdgeS005G023082F03LogH5_exact hBridge32
theorem q11EdgeS005G023082F03LogH3_exact : hsum (q11EdgeS005G023082F03LogY ^ 2) 3 3 = q11EdgeS005G023082F03LogH3 := by
  have hBridge1 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge8 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F03LogH3 = N3.frac (481007778724273484727509128158854723491387122479) (3362545537752270860640706525887200453363577044853) := by simp only [q11EdgeS005G023082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F03LogH4 = N3.frac (767311081785082528622996) (6896085931655877825966339) := by simp only [q11EdgeS005G023082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6896085931655877825966339 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (480363648250324408662958075126742921909082434979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (119923511232900390625 : Int) * (767311081785082528622996 : Int) * (480363648250324408662958075126742921909082434979 : Int) = (92018639135582294935864718873114511757812500 : Int) * 69657433653089675009761 * 6896085931655877825966339 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH4) = N3.frac (92018639135582294935864718873114511757812500) (480363648250324408662958075126742921909082434979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (480363648250324408662958075126742921909082434979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3362545537752270860640706525887200453363577044853 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 480363648250324408662958075126742921909082434979 + (92018639135582294935864718873114511757812500 : Int) * 7) * (3362545537752270860640706525887200453363577044853 : Int) = (481007778724273484727509128158854723491387122479 : Int) * 7 * 480363648250324408662958075126742921909082434979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH4)) = N3.frac (481007778724273484727509128158854723491387122479) (3362545537752270860640706525887200453363577044853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3362545537752270860640706525887200453363577044853 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3362545537752270860640706525887200453363577044853 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (481007778724273484727509128158854723491387122479 : Int) * 3362545537752270860640706525887200453363577044853 = (481007778724273484727509128158854723491387122479 : Int) * 3362545537752270860640706525887200453363577044853 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH4)) = q11EdgeS005G023082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F03LogY ^ 2) 3 2 q11EdgeS005G023082F03LogH4 q11EdgeS005G023082F03LogH3 q11EdgeS005G023082F03LogH4_exact hBridge32
theorem q11EdgeS005G023082F03LogH2_exact : hsum (q11EdgeS005G023082F03LogY ^ 2) 2 4 = q11EdgeS005G023082F03LogH2 := by
  have hBridge1 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge8 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F03LogH2 = N3.frac (234514713410246314912941338939938292129565118659150190676875337401607008) (1171131463507357752645424828907298318852538798942209975173940341549050665) := by simp only [q11EdgeS005G023082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F03LogH3 = N3.frac (481007778724273484727509128158854723491387122479) (3362545537752270860640706525887200453363577044853) := by simp only [q11EdgeS005G023082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3362545537752270860640706525887200453363577044853 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (234226292701471550529084965781459663770507759788441995034788068309810133 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (119923511232900390625 : Int) * (481007778724273484727509128158854723491387122479 : Int) * (234226292701471550529084965781459663770507759788441995034788068309810133 : Int) = (57684141754952876771274631695725671811471774141639128417453818359375 : Int) * 69657433653089675009761 * 3362545537752270860640706525887200453363577044853 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH3) = N3.frac (57684141754952876771274631695725671811471774141639128417453818359375) (234226292701471550529084965781459663770507759788441995034788068309810133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (234226292701471550529084965781459663770507759788441995034788068309810133 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1171131463507357752645424828907298318852538798942209975173940341549050665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 234226292701471550529084965781459663770507759788441995034788068309810133 + (57684141754952876771274631695725671811471774141639128417453818359375 : Int) * 5) * (1171131463507357752645424828907298318852538798942209975173940341549050665 : Int) = (234514713410246314912941338939938292129565118659150190676875337401607008 : Int) * 5 * 234226292701471550529084965781459663770507759788441995034788068309810133 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH3)) = N3.frac (234514713410246314912941338939938292129565118659150190676875337401607008) (1171131463507357752645424828907298318852538798942209975173940341549050665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1171131463507357752645424828907298318852538798942209975173940341549050665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1171131463507357752645424828907298318852538798942209975173940341549050665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (234514713410246314912941338939938292129565118659150190676875337401607008 : Int) * 1171131463507357752645424828907298318852538798942209975173940341549050665 = (234514713410246314912941338939938292129565118659150190676875337401607008 : Int) * 1171131463507357752645424828907298318852538798942209975173940341549050665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH3)) = q11EdgeS005G023082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F03LogY ^ 2) 2 3 q11EdgeS005G023082F03LogH3 q11EdgeS005G023082F03LogH2 q11EdgeS005G023082F03LogH3_exact hBridge32
theorem q11EdgeS005G023082F03LogH1_exact : hsum (q11EdgeS005G023082F03LogY ^ 2) 1 5 = q11EdgeS005G023082F03LogH1 := by
  have hBridge1 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge8 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F03LogH1 = N3.frac (5444158913460892455140965693822868952301362934158790812077096207324058939746983742349464736071) (16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213) := by simp only [q11EdgeS005G023082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F03LogH2 = N3.frac (234514713410246314912941338939938292129565118659150190676875337401607008) (1171131463507357752645424828907298318852538798942209975173940341549050665) := by simp only [q11EdgeS005G023082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1171131463507357752645424828907298318852538798942209975173940341549050665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (119923511232900390625 : Int) * (234514713410246314912941338939938292129565118659150190676875337401607008 : Int) * (16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 : Int) = (5624765573586817963945575464681843764468653516621596477876182521939565735365606533187500000 : Int) * 69657433653089675009761 * 1171131463507357752645424828907298318852538798942209975173940341549050665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH2) = N3.frac (5624765573586817963945575464681843764468653516621596477876182521939565735365606533187500000) (16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 + (5624765573586817963945575464681843764468653516621596477876182521939565735365606533187500000 : Int) * 3) * (16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 : Int) = (5444158913460892455140965693822868952301362934158790812077096207324058939746983742349464736071 : Int) * 3 * 16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH2)) = N3.frac (5444158913460892455140965693822868952301362934158790812077096207324058939746983742349464736071) (16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5444158913460892455140965693822868952301362934158790812077096207324058939746983742349464736071 : Int) * 16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 = (5444158913460892455140965693822868952301362934158790812077096207324058939746983742349464736071 : Int) * 16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH2)) = q11EdgeS005G023082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F03LogY ^ 2) 1 4 q11EdgeS005G023082F03LogH2 q11EdgeS005G023082F03LogH1 q11EdgeS005G023082F03LogH2_exact hBridge32
theorem q11EdgeS005G023082F03LogH0_exact : hsum (q11EdgeS005G023082F03LogY ^ 2) 0 6 = q11EdgeS005G023082F03LogH0 := by
  have hBridge1 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge8 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G023082F03LogH0 = N3.frac (1137155877382179871558149017213367631873985802483976880137725104457656657291691773446325623957758927904202645506601468) (1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093) := by simp only [q11EdgeS005G023082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G023082F03LogH1 = N3.frac (5444158913460892455140965693822868952301362934158790812077096207324058939746983742349464736071) (16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213) := by simp only [q11EdgeS005G023082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (119923511232900390625 : Int) * (5444158913460892455140965693822868952301362934158790812077096207324058939746983742349464736071 : Int) * (1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 : Int) = (652882652612122121983532029397235656383941301698755945784305115777501737126875055070063052379037357571598427734375 : Int) * 69657433653089675009761 * 16315602443661916911531060355074561325610682841926507646797660074406358122034854407448831708213 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH1) = N3.frac (652882652612122121983532029397235656383941301698755945784305115777501737126875055070063052379037357571598427734375) (1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 + (652882652612122121983532029397235656383941301698755945784305115777501737126875055070063052379037357571598427734375 : Int) * 1) * (1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 : Int) = (1137155877382179871558149017213367631873985802483976880137725104457656657291691773446325623957758927904202645506601468 : Int) * 1 * 1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH1)) = N3.frac (1137155877382179871558149017213367631873985802483976880137725104457656657291691773446325623957758927904202645506601468) (1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1137155877382179871558149017213367631873985802483976880137725104457656657291691773446325623957758927904202645506601468 : Int) * 1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 = (1137155877382179871558149017213367631873985802483976880137725104457656657291691773446325623957758927904202645506601468 : Int) * 1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G023082F03LogY ^ 2) * q11EdgeS005G023082F03LogH1)) = q11EdgeS005G023082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G023082F03LogY ^ 2) 0 5 q11EdgeS005G023082F03LogH1 q11EdgeS005G023082F03LogH0 q11EdgeS005G023082F03LogH1_exact hBridge32
theorem q11EdgeS005G023082F03LogP0_exact : (q11EdgeS005G023082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G023082F03LogP0 := by
  have hBridge1 : q11EdgeS005G023082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G023082F03LogP1_exact : (q11EdgeS005G023082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G023082F03LogP1 := by
  have hBridge1 : q11EdgeS005G023082F03LogP1 = N3.frac (119923511232900390625) (69657433653089675009761) := by simp only [q11EdgeS005G023082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge10 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (119923511232900390625 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 1 * 69657433653089675009761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F03LogP0 * (q11EdgeS005G023082F03LogY ^ 2)) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (119923511232900390625 : Int) * 69657433653089675009761 = (119923511232900390625 : Int) * 69657433653089675009761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F03LogP0 * (q11EdgeS005G023082F03LogY ^ 2)) = q11EdgeS005G023082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F03LogY ^ 2) 0 q11EdgeS005G023082F03LogP0 q11EdgeS005G023082F03LogP1 q11EdgeS005G023082F03LogP0_exact hBridge19
theorem q11EdgeS005G023082F03LogP2_exact : (q11EdgeS005G023082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G023082F03LogP2 := by
  have hBridge1 : q11EdgeS005G023082F03LogP2 = N3.frac (14381648546427586168285560703277587890625) (4852158063134589986494526011381241635445277121) := by simp only [q11EdgeS005G023082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F03LogP1 = N3.frac (119923511232900390625) (69657433653089675009761) := by simp only [q11EdgeS005G023082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge10 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge9.trans hBridge8
  have hInt11 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4852158063134589986494526011381241635445277121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (119923511232900390625 : Int) * (119923511232900390625 : Int) * (4852158063134589986494526011381241635445277121 : Int) = (14381648546427586168285560703277587890625 : Int) * 69657433653089675009761 * 69657433653089675009761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F03LogP1 * (q11EdgeS005G023082F03LogY ^ 2)) = N3.frac (14381648546427586168285560703277587890625) (4852158063134589986494526011381241635445277121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4852158063134589986494526011381241635445277121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4852158063134589986494526011381241635445277121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14381648546427586168285560703277587890625 : Int) * 4852158063134589986494526011381241635445277121 = (14381648546427586168285560703277587890625 : Int) * 4852158063134589986494526011381241635445277121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F03LogP1 * (q11EdgeS005G023082F03LogY ^ 2)) = q11EdgeS005G023082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F03LogY ^ 2) 1 q11EdgeS005G023082F03LogP1 q11EdgeS005G023082F03LogP2 q11EdgeS005G023082F03LogP1_exact hBridge19
theorem q11EdgeS005G023082F03LogP3_exact : (q11EdgeS005G023082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G023082F03LogP3 := by
  have hBridge1 : q11EdgeS005G023082F03LogP3 = N3.frac (1724697791005134204850289557010231621795333921909332275390625) (337988878357101804515274120896767191588034285409007207842407024978081) := by simp only [q11EdgeS005G023082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F03LogP2 = N3.frac (14381648546427586168285560703277587890625) (4852158063134589986494526011381241635445277121) := by simp only [q11EdgeS005G023082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge10 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge9.trans hBridge8
  have hInt11 : (4852158063134589986494526011381241635445277121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (337988878357101804515274120896767191588034285409007207842407024978081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14381648546427586168285560703277587890625 : Int) * (119923511232900390625 : Int) * (337988878357101804515274120896767191588034285409007207842407024978081 : Int) = (1724697791005134204850289557010231621795333921909332275390625 : Int) * 4852158063134589986494526011381241635445277121 * 69657433653089675009761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F03LogP2 * (q11EdgeS005G023082F03LogY ^ 2)) = N3.frac (1724697791005134204850289557010231621795333921909332275390625) (337988878357101804515274120896767191588034285409007207842407024978081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (337988878357101804515274120896767191588034285409007207842407024978081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (337988878357101804515274120896767191588034285409007207842407024978081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1724697791005134204850289557010231621795333921909332275390625 : Int) * 337988878357101804515274120896767191588034285409007207842407024978081 = (1724697791005134204850289557010231621795333921909332275390625 : Int) * 337988878357101804515274120896767191588034285409007207842407024978081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F03LogP2 * (q11EdgeS005G023082F03LogY ^ 2)) = q11EdgeS005G023082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F03LogY ^ 2) 2 q11EdgeS005G023082F03LogP2 q11EdgeS005G023082F03LogP3 q11EdgeS005G023082F03LogP2_exact hBridge19
theorem q11EdgeS005G023082F03LogP4_exact : (q11EdgeS005G023082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G023082F03LogP4 := by
  have hBridge1 : q11EdgeS005G023082F03LogP4 = N3.frac (206831814912962702107010320733482846480961719170627484345459379255771636962890625) (23543437869642015745355065447438039430895646236546187080516104003472378242474537384486048641) := by simp only [q11EdgeS005G023082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F03LogP3 = N3.frac (1724697791005134204850289557010231621795333921909332275390625) (337988878357101804515274120896767191588034285409007207842407024978081) := by simp only [q11EdgeS005G023082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge10 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge9.trans hBridge8
  have hInt11 : (337988878357101804515274120896767191588034285409007207842407024978081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23543437869642015745355065447438039430895646236546187080516104003472378242474537384486048641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1724697791005134204850289557010231621795333921909332275390625 : Int) * (119923511232900390625 : Int) * (23543437869642015745355065447438039430895646236546187080516104003472378242474537384486048641 : Int) = (206831814912962702107010320733482846480961719170627484345459379255771636962890625 : Int) * 337988878357101804515274120896767191588034285409007207842407024978081 * 69657433653089675009761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F03LogP3 * (q11EdgeS005G023082F03LogY ^ 2)) = N3.frac (206831814912962702107010320733482846480961719170627484345459379255771636962890625) (23543437869642015745355065447438039430895646236546187080516104003472378242474537384486048641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23543437869642015745355065447438039430895646236546187080516104003472378242474537384486048641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (23543437869642015745355065447438039430895646236546187080516104003472378242474537384486048641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (206831814912962702107010320733482846480961719170627484345459379255771636962890625 : Int) * 23543437869642015745355065447438039430895646236546187080516104003472378242474537384486048641 = (206831814912962702107010320733482846480961719170627484345459379255771636962890625 : Int) * 23543437869642015745355065447438039430895646236546187080516104003472378242474537384486048641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F03LogP3 * (q11EdgeS005G023082F03LogY ^ 2)) = q11EdgeS005G023082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F03LogY ^ 2) 3 q11EdgeS005G023082F03LogP3 q11EdgeS005G023082F03LogP4 q11EdgeS005G023082F03LogP3_exact hBridge19
theorem q11EdgeS005G023082F03LogP5_exact : (q11EdgeS005G023082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G023082F03LogP5 := by
  have hBridge1 : q11EdgeS005G023082F03LogP5 = N3.frac (24803997479035857135626489072373572458005615481690547016315717798651263592546456493437290191650390625) (1639975461370227632664019459139928421670421156107183440392410965861297482762719911098492872879336061394849995784801) := by simp only [q11EdgeS005G023082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F03LogP4 = N3.frac (206831814912962702107010320733482846480961719170627484345459379255771636962890625) (23543437869642015745355065447438039430895646236546187080516104003472378242474537384486048641) := by simp only [q11EdgeS005G023082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge10 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge9.trans hBridge8
  have hInt11 : (23543437869642015745355065447438039430895646236546187080516104003472378242474537384486048641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1639975461370227632664019459139928421670421156107183440392410965861297482762719911098492872879336061394849995784801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (206831814912962702107010320733482846480961719170627484345459379255771636962890625 : Int) * (119923511232900390625 : Int) * (1639975461370227632664019459139928421670421156107183440392410965861297482762719911098492872879336061394849995784801 : Int) = (24803997479035857135626489072373572458005615481690547016315717798651263592546456493437290191650390625 : Int) * 23543437869642015745355065447438039430895646236546187080516104003472378242474537384486048641 * 69657433653089675009761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F03LogP4 * (q11EdgeS005G023082F03LogY ^ 2)) = N3.frac (24803997479035857135626489072373572458005615481690547016315717798651263592546456493437290191650390625) (1639975461370227632664019459139928421670421156107183440392410965861297482762719911098492872879336061394849995784801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1639975461370227632664019459139928421670421156107183440392410965861297482762719911098492872879336061394849995784801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1639975461370227632664019459139928421670421156107183440392410965861297482762719911098492872879336061394849995784801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24803997479035857135626489072373572458005615481690547016315717798651263592546456493437290191650390625 : Int) * 1639975461370227632664019459139928421670421156107183440392410965861297482762719911098492872879336061394849995784801 = (24803997479035857135626489072373572458005615481690547016315717798651263592546456493437290191650390625 : Int) * 1639975461370227632664019459139928421670421156107183440392410965861297482762719911098492872879336061394849995784801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F03LogP4 * (q11EdgeS005G023082F03LogY ^ 2)) = q11EdgeS005G023082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F03LogY ^ 2) 4 q11EdgeS005G023082F03LogP4 q11EdgeS005G023082F03LogP5 q11EdgeS005G023082F03LogP4_exact hBridge19
theorem q11EdgeS005G023082F03LogP6_exact : (q11EdgeS005G023082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G023082F03LogP6 := by
  have hBridge1 : q11EdgeS005G023082F03LogP6 = N3.frac (2974582470297989584527698129431274821830032387676535867836431098369309518237788882155658853889690362848341464996337890625) (114236481893091760607307366756734446343108236135981822596933539718972384421074008638704197278160381171909941610747887791955185838530442561) := by simp only [q11EdgeS005G023082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082F03LogP5 = N3.frac (24803997479035857135626489072373572458005615481690547016315717798651263592546456493437290191650390625) (1639975461370227632664019459139928421670421156107183440392410965861297482762719911098492872879336061394849995784801) := by simp only [q11EdgeS005G023082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge10 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge9.trans hBridge8
  have hInt11 : (1639975461370227632664019459139928421670421156107183440392410965861297482762719911098492872879336061394849995784801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (114236481893091760607307366756734446343108236135981822596933539718972384421074008638704197278160381171909941610747887791955185838530442561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24803997479035857135626489072373572458005615481690547016315717798651263592546456493437290191650390625 : Int) * (119923511232900390625 : Int) * (114236481893091760607307366756734446343108236135981822596933539718972384421074008638704197278160381171909941610747887791955185838530442561 : Int) = (2974582470297989584527698129431274821830032387676535867836431098369309518237788882155658853889690362848341464996337890625 : Int) * 1639975461370227632664019459139928421670421156107183440392410965861297482762719911098492872879336061394849995784801 * 69657433653089675009761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G023082F03LogP5 * (q11EdgeS005G023082F03LogY ^ 2)) = N3.frac (2974582470297989584527698129431274821830032387676535867836431098369309518237788882155658853889690362848341464996337890625) (114236481893091760607307366756734446343108236135981822596933539718972384421074008638704197278160381171909941610747887791955185838530442561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (114236481893091760607307366756734446343108236135981822596933539718972384421074008638704197278160381171909941610747887791955185838530442561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (114236481893091760607307366756734446343108236135981822596933539718972384421074008638704197278160381171909941610747887791955185838530442561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2974582470297989584527698129431274821830032387676535867836431098369309518237788882155658853889690362848341464996337890625 : Int) * 114236481893091760607307366756734446343108236135981822596933539718972384421074008638704197278160381171909941610747887791955185838530442561 = (2974582470297989584527698129431274821830032387676535867836431098369309518237788882155658853889690362848341464996337890625 : Int) * 114236481893091760607307366756734446343108236135981822596933539718972384421074008638704197278160381171909941610747887791955185838530442561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G023082F03LogP5 * (q11EdgeS005G023082F03LogY ^ 2)) = q11EdgeS005G023082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F03LogY ^ 2) 5 q11EdgeS005G023082F03LogP5 q11EdgeS005G023082F03LogP6 q11EdgeS005G023082F03LogP5_exact hBridge19
def q11EdgeS005G023082F03LogPositive : QI := ⟨((2957198396609 : Rat) / 1099511627776), ((2957198396611 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G023082F03LogPositive_exact : logPos q11EdgeS005G023082F03LogArgument q11EdgeS005G023082F03LogK = q11EdgeS005G023082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G023082F03LogArgument q11EdgeS005G023082F03LogK q11EdgeS005G023082F03LogDown q11EdgeS005G023082F03LogUp q11EdgeS005G023082F03LogY q11EdgeS005G023082F03LogH0 q11EdgeS005G023082F03LogP6 q11EdgeS005G023082F03LogPositive
    q11EdgeS005G023082F03LogDown_exact q11EdgeS005G023082F03LogUp_exact q11EdgeS005G023082F03LogY_exact q11EdgeS005G023082F03LogH0_exact q11EdgeS005G023082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F03LogDown = N3.frac (126487994097) (137438953472) := by simp only [q11EdgeS005G023082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082F03LogUp = N3.frac (1011903952777) (1099511627776) := by simp only [q11EdgeS005G023082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082F03LogY = N3.frac (-10950959375) (263926947569) := by simp only [q11EdgeS005G023082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G023082F03LogH0 = N3.frac (1137155877382179871558149017213367631873985802483976880137725104457656657291691773446325623957758927904202645506601468) (1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093) := by simp only [q11EdgeS005G023082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082F03LogP6 = N3.frac (2974582470297989584527698129431274821830032387676535867836431098369309518237788882155658853889690362848341464996337890625) (114236481893091760607307366756734446343108236135981822596933539718972384421074008638704197278160381171909941610747887791955185838530442561) := by simp only [q11EdgeS005G023082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (126487994097 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G023082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (263926947569 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-10950959375 : Int) * 1 < (0 : Int) * 263926947569 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G023082F03LogY) = N3.frac (10950959375) (263926947569) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10950959375) (263926947569))
  have hInt18 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-10950959375 : Int) * (1137155877382179871558149017213367631873985802483976880137725104457656657291691773446325623957758927904202645506601468 : Int) * (299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917 : Int) = (-12452947816254733122376007837699764643591973642328804902827472023833429461699614136032415650982944735522477062710318970383362500 : Int) * 263926947569 * 1136502994729567749436165485183970396217601861182278124191940799341879155554564898391255560905379890546631047078867093 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogH0) = N3.frac (-12452947816254733122376007837699764643591973642328804902827472023833429461699614136032415650982944735522477062710318970383362500) (299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-12452947816254733122376007837699764643591973642328804902827472023833429461699614136032415650982944735522477062710318970383362500 : Int) * (299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917 : Int) = (-24905895632509466244752015675399529287183947284657609805654944047666858923399228272064831301965889471044954125420637940766725000 : Int) * 1 * 299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogH0)) = N3.frac (-24905895632509466244752015675399529287183947284657609805654944047666858923399228272064831301965889471044954125420637940766725000) (299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (114236481893091760607307366756734446343108236135981822596933539718972384421074008638704197278160381171909941610747887791955185838530442561 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30150085967065046965110710984272105797653771223153345646877937757586803497659712296655935739133267430331729935089709188144851512803475413807413084209 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10950959375 : Int) * (2974582470297989584527698129431274821830032387676535867836431098369309518237788882155658853889690362848341464996337890625 : Int) * (30150085967065046965110710984272105797653771223153345646877937757586803497659712296655935739133267430331729935089709188144851512803475413807413084209 : Int) = (32574531789820428084335950777665382428321047832379994929407126103228937281022847638313282535305059894881196669302880764007568359375 : Int) * 263926947569 * 114236481893091760607307366756734446343108236135981822596933539718972384421074008638704197278160381171909941610747887791955185838530442561 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G023082F03LogY) * q11EdgeS005G023082F03LogP6) = N3.frac (32574531789820428084335950777665382428321047832379994929407126103228937281022847638313282535305059894881196669302880764007568359375) (30150085967065046965110710984272105797653771223153345646877937757586803497659712296655935739133267430331729935089709188144851512803475413807413084209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (263926947569 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-10950959375 : Int) * (-10950959375 : Int) * (69657433653089675009761 : Int) = (119923511232900390625 : Int) * 263926947569 * 263926947569 := by decide +kernel
  have hBridge37 : (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) = N3.frac (119923511232900390625) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G023082F03LogY ^ 2) = (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogY) := pow_two q11EdgeS005G023082F03LogY
  have hBridge39 : (q11EdgeS005G023082F03LogY ^ 2) = N3.frac (119923511232900390625) (69657433653089675009761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 69657433653089675009761 - (119923511232900390625 : Int) * 1) * (69657433653089675009761 : Int) = (69537510141856774619136 : Int) * 1 * 69657433653089675009761 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G023082F03LogY ^ 2)) = N3.frac (69537510141856774619136) (69657433653089675009761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (30150085967065046965110710984272105797653771223153345646877937757586803497659712296655935739133267430331729935089709188144851512803475413807413084209 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (69657433653089675009761 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (30098179027869565105384210893215982609003935676457954219108909714319567741090784255085654235181598967987697310575820352951730133724786580374981443584 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (69537510141856774619136 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (32574531789820428084335950777665382428321047832379994929407126103228937281022847638313282535305059894881196669302880764007568359375 : Int) * 69657433653089675009761 * (30098179027869565105384210893215982609003935676457954219108909714319567741090784255085654235181598967987697310575820352951730133724786580374981443584 : Int) = (32574531789820428084335950777665382428321047832379994929407126103228937281022847638313282535305059894881196669302880764007568359375 : Int) * 30150085967065046965110710984272105797653771223153345646877937757586803497659712296655935739133267430331729935089709188144851512803475413807413084209 * (69537510141856774619136 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G023082F03LogY) * q11EdgeS005G023082F03LogP6) / ((1 : Rat) - (q11EdgeS005G023082F03LogY ^ 2))) = N3.frac (32574531789820428084335950777665382428321047832379994929407126103228937281022847638313282535305059894881196669302880764007568359375) (30098179027869565105384210893215982609003935676457954219108909714319567741090784255085654235181598967987697310575820352951730133724786580374981443584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (30098179027869565105384210893215982609003935676457954219108909714319567741090784255085654235181598967987697310575820352951730133724786580374981443584 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (15049089513934782552692105446607991304501967838228977109554454857159783870545392127542827117590799483993848655287910176475865066862393290187490721792 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (32574531789820428084335950777665382428321047832379994929407126103228937281022847638313282535305059894881196669302880764007568359375 : Int) * (15049089513934782552692105446607991304501967838228977109554454857159783870545392127542827117590799483993848655287910176475865066862393290187490721792 : Int) = (32574531789820428084335950777665382428321047832379994929407126103228937281022847638313282535305059894881196669302880764007568359375 : Int) * 1 * 30098179027869565105384210893215982609003935676457954219108909714319567741090784255085654235181598967987697310575820352951730133724786580374981443584 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G023082F03LogY) * q11EdgeS005G023082F03LogP6) / ((1 : Rat) - (q11EdgeS005G023082F03LogY ^ 2)))) = N3.frac (32574531789820428084335950777665382428321047832379994929407126103228937281022847638313282535305059894881196669302880764007568359375) (15049089513934782552692105446607991304501967838228977109554454857159783870545392127542827117590799483993848655287910176475865066862393290187490721792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G023082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G023082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G023082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G023082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1011903952777 : Int) * 137438953472 - (126487994097 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G023082F03LogUp - q11EdgeS005G023082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1011903952776 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (126487994097 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (1011903952776 : Int) = (1 : Int) * 1099511627776 * (126487994097 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082F03LogUp - q11EdgeS005G023082F03LogDown) / q11EdgeS005G023082F03LogDown) = N3.frac (1) (1011903952776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (15049089513934782552692105446607991304501967838228977109554454857159783870545392127542827117590799483993848655287910176475865066862393290187490721792 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-24905895632509466244752015675399529287183947284657609805654944047666858923399228272064831301965889471044954125420637940766725000 : Int) * 15049089513934782552692105446607991304501967838228977109554454857159783870545392127542827117590799483993848655287910176475865066862393290187490721792 - (32574531789820428084335950777665382428321047832379994929407126103228937281022847638313282535305059894881196669302880764007568359375 : Int) * 299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917) * (3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952 : Int) = (-288648995022942233777670967085193518885477791165528117537884938592916479266540353419849000328141461376354188875958070678805989950690921009031132615625 : Int) * 299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917 * 15049089513934782552692105446607991304501967838228977109554454857159783870545392127542827117590799483993848655287910176475865066862393290187490721792 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082F03LogY) * q11EdgeS005G023082F03LogP6) / ((1 : Rat) - (q11EdgeS005G023082F03LogY ^ 2))))) = N3.frac (-288648995022942233777670967085193518885477791165528117537884938592916479266540353419849000328141461376354188875958070678805989950690921009031132615625) (3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G023082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1657647932872264275394380740245078082723595891299673896935977493287997281120293417674252063829171505357064742742303491003954329702955651299147776000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-288648995022942233777670967085193518885477791165528117537884938592916479266540353419849000328141461376354188875958070678805989950690921009031132615625 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952) * (1657647932872264275394380740245078082723595891299673896935977493287997281120293417674252063829171505357064742742303491003954329702955651299147776000000000000000000000 : Int) = (4458337397620798122857124083641056184262661360888677468619444043703699624842268019542457239845212006221601133461618682176073821203593236297420821875291777636610798243 : Int) * 3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082F03LogY) * q11EdgeS005G023082F03LogP6) / ((1 : Rat) - (q11EdgeS005G023082F03LogY ^ 2))))) + ((q11EdgeS005G023082F03LogK : Rat) * L2.lo)) = N3.frac (4458337397620798122857124083641056184262661360888677468619444043703699624842268019542457239845212006221601133461618682176073821203593236297420821875291777636610798243) (1657647932872264275394380740245078082723595891299673896935977493287997281120293417674252063829171505357064742742303491003954329702955651299147776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (15049089513934782552692105446607991304501967838228977109554454857159783870545392127542827117590799483993848655287910176475865066862393290187490721792 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-24905895632509466244752015675399529287183947284657609805654944047666858923399228272064831301965889471044954125420637940766725000 : Int) * 15049089513934782552692105446607991304501967838228977109554454857159783870545392127542827117590799483993848655287910176475865066862393290187490721792 + (32574531789820428084335950777665382428321047832379994929407126103228937281022847638313282535305059894881196669302880764007568359375 : Int) * 299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917) * (3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952 : Int) = (-288648995022942218728237280188155743922268531884121435653560840033358821880448093728079976495585852475617657565020399243693128732760008037534550584375 : Int) * 299953766302002110739472177320557201081771162331171934835582029840256089593983645056316718871153884542327651111971725862130446917 * 15049089513934782552692105446607991304501967838228977109554454857159783870545392127542827117590799483993848655287910176475865066862393290187490721792 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F03LogY) * q11EdgeS005G023082F03LogP6) / ((1 : Rat) - (q11EdgeS005G023082F03LogY ^ 2))))) = N3.frac (-288648995022942218728237280188155743922268531884121435653560840033358821880448093728079976495585852475617657565020399243693128732760008037534550584375) (3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1011903952776 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-288648995022942218728237280188155743922268531884121435653560840033358821880448093728079976495585852475617657565020399243693128732760008037534550584375 : Int) * 1011903952776 + (1 : Int) * 3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952) * (3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952 : Int) = (-288648995019506774417359611054958401581218648985072094416312065149433840666343571037223961365250512780231972306639980072380017808347934239149539847223 : Int) * 3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952 * 1011903952776 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F03LogY) * q11EdgeS005G023082F03LogP6) / ((1 : Rat) - (q11EdgeS005G023082F03LogY ^ 2))))) + ((q11EdgeS005G023082F03LogUp - q11EdgeS005G023082F03LogDown) / q11EdgeS005G023082F03LogDown)) = N3.frac (-288648995019506774417359611054958401581218648985072094416312065149433840666343571037223961365250512780231972306639980072380017808347934239149539847223) (3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G023082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1657647932872264275394380740245078082723595891299673896935977493287997281120293417674252063829171505357064742742303491003954329702955651299147776000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-288648995019506774417359611054958401581218648985072094416312065149433840666343571037223961365250512780231972306639980072380017808347934239149539847223 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952) * (1657647932872264275394380740245078082723595891299673896935977493287997281120293417674252063829171505357064742742303491003954329702955651299147776000000000000000000000 : Int) = (4458337397622436277542247868059691960965039942704931992415016654428151745360678272433349592549868078324134373220096841760899474422734727125431997073933960654405045597 : Int) * 3476339677718934769671876358166445991339954570630893712307079072003910074095985581462393064163474680802579039371507250765924830445212850033310356733952 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F03LogY) * q11EdgeS005G023082F03LogP6) / ((1 : Rat) - (q11EdgeS005G023082F03LogY ^ 2))))) + ((q11EdgeS005G023082F03LogUp - q11EdgeS005G023082F03LogDown) / q11EdgeS005G023082F03LogDown)) + ((q11EdgeS005G023082F03LogK : Rat) * L2.hi)) = N3.frac (4458337397622436277542247868059691960965039942704931992415016654428151745360678272433349592549868078324134373220096841760899474422734727125431997073933960654405045597) (1657647932872264275394380740245078082723595891299673896935977493287997281120293417674252063829171505357064742742303491003954329702955651299147776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1657647932872264275394380740245078082723595891299673896935977493287997281120293417674252063829171505357064742742303491003954329702955651299147776000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2957198396609 : Int) * 1657647932872264275394380740245078082723595891299673896935977493287997281120293417674252063829171505357064742742303491003954329702955651299147776000000000000000000000 ≤ (4458337397620798122857124083641056184262661360888677468619444043703699624842268019542457239845212006221601133461618682176073821203593236297420821875291777636610798243 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (4458337397620798122857124083641056184262661360888677468619444043703699624842268019542457239845212006221601133461618682176073821203593236297420821875291777636610798243 : Int) * 1099511627776 < ((2957198396609 : Int)+1) * 1657647932872264275394380740245078082723595891299673896935977493287997281120293417674252063829171505357064742742303491003954329702955651299147776000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082F03LogY) * q11EdgeS005G023082F03LogP6) / ((1 : Rat) - (q11EdgeS005G023082F03LogY ^ 2))))) + ((q11EdgeS005G023082F03LogK : Rat) * L2.lo))) = N3.frac (2957198396609) 1099511627776 := root129_rdn_cert (2957198396609 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1657647932872264275394380740245078082723595891299673896935977493287997281120293417674252063829171505357064742742303491003954329702955651299147776000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2957198396611 : Int)-1) * 1657647932872264275394380740245078082723595891299673896935977493287997281120293417674252063829171505357064742742303491003954329702955651299147776000000000000000000000 < (4458337397622436277542247868059691960965039942704931992415016654428151745360678272433349592549868078324134373220096841760899474422734727125431997073933960654405045597 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (4458337397622436277542247868059691960965039942704931992415016654428151745360678272433349592549868078324134373220096841760899474422734727125431997073933960654405045597 : Int) * 1099511627776 ≤ (2957198396611 : Int) * 1657647932872264275394380740245078082723595891299673896935977493287997281120293417674252063829171505357064742742303491003954329702955651299147776000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F03LogY) * q11EdgeS005G023082F03LogP6) / ((1 : Rat) - (q11EdgeS005G023082F03LogY ^ 2))))) + ((q11EdgeS005G023082F03LogUp - q11EdgeS005G023082F03LogDown) / q11EdgeS005G023082F03LogDown)) + ((q11EdgeS005G023082F03LogK : Rat) * L2.hi))) = N3.frac (2957198396611) 1099511627776 := root129_rup_cert (2957198396611 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G023082F03LogPositive.lo = N3.frac (2957198396609) (1099511627776) := by simp only [q11EdgeS005G023082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G023082F03LogPositive.hi = N3.frac (2957198396611) (1099511627776) := by simp only [q11EdgeS005G023082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2957198396609 : Int) * 1099511627776 = (2957198396609 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G023082F03LogY) * q11EdgeS005G023082F03LogP6) / ((1 : Rat) - (q11EdgeS005G023082F03LogY ^ 2))))) + ((q11EdgeS005G023082F03LogK : Rat) * L2.lo))) = q11EdgeS005G023082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2957198396611 : Int) * 1099511627776 = (2957198396611 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G023082F03LogY * q11EdgeS005G023082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G023082F03LogY) * q11EdgeS005G023082F03LogP6) / ((1 : Rat) - (q11EdgeS005G023082F03LogY ^ 2))))) + ((q11EdgeS005G023082F03LogUp - q11EdgeS005G023082F03LogDown) / q11EdgeS005G023082F03LogDown)) + ((q11EdgeS005G023082F03LogK : Rat) * L2.hi))) = q11EdgeS005G023082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G023082F03LogValue : QI := ⟨((2957198396609 : Rat) / 1099511627776), ((2957198396611 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G023082F03LogValue_exact : logI q11EdgeS005G023082F03LogArgument = q11EdgeS005G023082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G023082F03LogArgument q11EdgeS005G023082F03LogK q11EdgeS005G023082F03LogPositive q11EdgeS005G023082F03LogValue q11EdgeS005G023082F03LogK_exact q11EdgeS005G023082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F03LogArgument = N3.frac (15277407615345211137702495902309875386292816281) (1037505046134888753246295861253029182025000000) := by simp only [q11EdgeS005G023082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1037505046134888753246295861253029182025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1037505046134888753246295861253029182025000000 < (15277407615345211137702495902309875386292816281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G023082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082F03LogPositive.lo = N3.frac (2957198396609) (1099511627776) := by simp only [q11EdgeS005G023082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G023082F03LogPositive.hi = N3.frac (2957198396611) (1099511627776) := by simp only [q11EdgeS005G023082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G023082F03LogValue.lo = N3.frac (2957198396609) (1099511627776) := by simp only [q11EdgeS005G023082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G023082F03LogValue.hi = N3.frac (2957198396611) (1099511627776) := by simp only [q11EdgeS005G023082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2957198396609 : Int) * 1099511627776 = (2957198396609 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G023082F03LogPositive.lo = q11EdgeS005G023082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2957198396611 : Int) * 1099511627776 = (2957198396611 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G023082F03LogPositive.hi = q11EdgeS005G023082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G023082F03AtanMagnitude : Rat := ((40227049060170265783447 : Rat) / 8903609321450000000000)
def q11EdgeS005G023082F03AtanReduced : Rat := ((8903609321450000000000 : Rat) / 40227049060170265783447)
def q11EdgeS005G023082F03AtanRatio : Rat := ((-4612611774370265783447 : Rat) / 169811805562131063133788)
def q11EdgeS005G023082F03AtanDown : Rat := ((-29866123051 : Rat) / 1099511627776)
def q11EdgeS005G023082F03AtanUp : Rat := ((-14933061525 : Rat) / 549755813888)
def q11EdgeS005G023082F03AtanIndex : Nat := 1
theorem q11EdgeS005G023082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G023082F03AtanArgument = q11EdgeS005G023082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G023082F03AtanArgument = N3.frac (40227049060170265783447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8903609321450000000000 ≤ (40227049060170265783447 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G023082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082F03AtanMagnitude = N3.frac (40227049060170265783447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (40227049060170265783447 : Int) * 8903609321450000000000 = (40227049060170265783447 : Int) * 8903609321450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082F03AtanArgument = q11EdgeS005G023082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G023082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082F03AtanMagnitude = q11EdgeS005G023082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G023082F03AtanMagnitude = N3.frac (40227049060170265783447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8903609321450000000000 < (40227049060170265783447 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G023082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8903609321450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (40227049060170265783447 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (40227049060170265783447 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8903609321450000000000 * (40227049060170265783447 : Int) = (8903609321450000000000 : Int) * 1 * (40227049060170265783447 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G023082F03AtanMagnitude) = N3.frac (8903609321450000000000) (40227049060170265783447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G023082F03AtanReduced = N3.frac (8903609321450000000000) (40227049060170265783447) := by simp only [q11EdgeS005G023082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (40227049060170265783447 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (40227049060170265783447 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8903609321450000000000 : Int) * 40227049060170265783447 = (8903609321450000000000 : Int) * 40227049060170265783447 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G023082F03AtanMagnitude) = q11EdgeS005G023082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G023082F03AtanIndex_exact : atIdx q11EdgeS005G023082F03AtanReduced = q11EdgeS005G023082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G023082F03AtanReduced = N3.frac (8903609321450000000000) (40227049060170265783447) := by simp only [q11EdgeS005G023082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (40227049060170265783447 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 40227049060170265783447 ≤ (8903609321450000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (40227049060170265783447 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8903609321450000000000 : Int) * 8 < (3 : Int) * 40227049060170265783447 := by decide +kernel
  have hBridge25 : q11EdgeS005G023082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G023082F03AtanIndex]
theorem q11EdgeS005G023082F03AtanRatio_exact : (q11EdgeS005G023082F03AtanReduced - (q11EdgeS005G023082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082F03AtanReduced * ((q11EdgeS005G023082F03AtanIndex : Rat) / 4)) = q11EdgeS005G023082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G023082F03AtanReduced = N3.frac (8903609321450000000000) (40227049060170265783447) := by simp only [q11EdgeS005G023082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G023082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G023082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G023082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G023082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (40227049060170265783447 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (160908196240681063133788 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8903609321450000000000 : Int) * 4 - (1 : Int) * 40227049060170265783447) * (160908196240681063133788 : Int) = (-4612611774370265783447 : Int) * 40227049060170265783447 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G023082F03AtanReduced - ((q11EdgeS005G023082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4612611774370265783447) (160908196240681063133788) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (40227049060170265783447 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40227049060170265783447 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8903609321450000000000 : Int) * (1 : Int) * (40227049060170265783447 : Int) = (2225902330362500000000 : Int) * 40227049060170265783447 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G023082F03AtanReduced * ((q11EdgeS005G023082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2225902330362500000000) (40227049060170265783447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (40227049060170265783447 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40227049060170265783447 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 40227049060170265783447 + (2225902330362500000000 : Int) * 1) * (40227049060170265783447 : Int) = (42452951390532765783447 : Int) * 1 * 40227049060170265783447 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G023082F03AtanReduced * ((q11EdgeS005G023082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (42452951390532765783447) (40227049060170265783447) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (160908196240681063133788 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (40227049060170265783447 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (169811805562131063133788 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42452951390532765783447 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-4612611774370265783447 : Int) * 40227049060170265783447 * (169811805562131063133788 : Int) = (-4612611774370265783447 : Int) * 160908196240681063133788 * (42452951390532765783447 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G023082F03AtanReduced - ((q11EdgeS005G023082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082F03AtanReduced * ((q11EdgeS005G023082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4612611774370265783447) (169811805562131063133788) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G023082F03AtanRatio = N3.frac (-4612611774370265783447) (169811805562131063133788) := by simp only [q11EdgeS005G023082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (169811805562131063133788 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (169811805562131063133788 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-4612611774370265783447 : Int) * 169811805562131063133788 = (-4612611774370265783447 : Int) * 169811805562131063133788 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082F03AtanReduced - ((q11EdgeS005G023082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082F03AtanReduced * ((q11EdgeS005G023082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082F03AtanDown_exact : rdn q11EdgeS005G023082F03AtanRatio = q11EdgeS005G023082F03AtanDown := by
  have hBridge1 : q11EdgeS005G023082F03AtanRatio = N3.frac (-4612611774370265783447) (169811805562131063133788) := by simp only [q11EdgeS005G023082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (169811805562131063133788 : Nat) := by decide +kernel
  have hInt3 : (-29866123051 : Int) * 169811805562131063133788 ≤ (-4612611774370265783447 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4612611774370265783447 : Int) * 1099511627776 < ((-29866123051 : Int)+1) * 169811805562131063133788 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G023082F03AtanRatio) = N3.frac (-29866123051) 1099511627776 := root129_rdn_cert (-29866123051 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-29866123051 : Int) * 1099511627776 = (-29866123051 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G023082F03AtanRatio) = q11EdgeS005G023082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G023082F03AtanUp_exact : rup q11EdgeS005G023082F03AtanRatio = q11EdgeS005G023082F03AtanUp := by
  have hBridge1 : q11EdgeS005G023082F03AtanRatio = N3.frac (-4612611774370265783447) (169811805562131063133788) := by simp only [q11EdgeS005G023082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (169811805562131063133788 : Nat) := by decide +kernel
  have hInt3 : ((-29866123050 : Int)-1) * 169811805562131063133788 < (-4612611774370265783447 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4612611774370265783447 : Int) * 1099511627776 ≤ (-29866123050 : Int) * 169811805562131063133788 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G023082F03AtanRatio) = N3.frac (-29866123050) 1099511627776 := root129_rup_cert (-29866123050 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G023082F03AtanUp = N3.frac (-14933061525) (549755813888) := by simp only [q11EdgeS005G023082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-29866123050 : Int) * 549755813888 = (-14933061525 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G023082F03AtanRatio) = q11EdgeS005G023082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G023082F03AtanH0 : Rat := ((8945296215504001298172804538174394447761190396697189056080204253630599069573990899861543730399944136525076789104700990136253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G023082F03AtanH1 : Rat := ((2465973432634772353212612824799443542151680913325200467384794325826305763468507278143082730585303387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G023082F03AtanH2 : Rat := ((1223780085183943339563412948481222667459045373468304402371964906852797222093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G023082F03AtanH3 : Rat := ((144605679727761052166390002568850937580442616155535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G023082F03AtanH4 : Rat := ((13290156148006043659830527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G023082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082F03AtanP1 : Rat := ((891985306097473548601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G023082F03AtanP2 : Rat := ((795637786293803582161038806488871509057201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G023082F03AtanP3 : Rat := ((709697214349994632568911456214772751314009256692237293362525801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G023082F03AtanP4 : Rat := ((633039486978504259345276567800434602610304784186834397838939021851876959375889954401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G023082F03AtanP5 : Rat := ((564661920564308742394751220549677729913623245582615106372549981063979548400007099821499943803933547343001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G023082F03AtanP6 : Rat := ((503670136056142227420716489803661750341941666421344990898241936991329538448863583537891296586130502427503719385218342390691601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G023082F03AtanH6_exact : hsum (-q11EdgeS005G023082F03AtanDown ^ 2) 6 0 = q11EdgeS005G023082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge8 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (-891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G023082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G023082F03AtanH5_exact : hsum (-q11EdgeS005G023082F03AtanDown ^ 2) 5 1 = q11EdgeS005G023082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge8 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (-891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-891985306097473548601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH6)) = q11EdgeS005G023082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F03AtanDown ^ 2) 5 0 q11EdgeS005G023082F03AtanH6 q11EdgeS005G023082F03AtanH5 q11EdgeS005G023082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_52e4119d7ce0db31 : q11EdgeS005G023082F03AtanH4 = N3.frac (13290156148006043659830527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanH4_exact : hsum (-q11EdgeS005G023082F03AtanDown ^ 2) 4 2 = q11EdgeS005G023082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge8 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (-891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F03AtanH4 = N3.frac (13290156148006043659830527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52e4119d7ce0db31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-891985306097473548601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-891985306097473548601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH5) = N3.frac (-891985306097473548601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-891985306097473548601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290156148006043659830527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH5)) = N3.frac (13290156148006043659830527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290156148006043659830527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290156148006043659830527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH5)) = q11EdgeS005G023082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F03AtanDown ^ 2) 4 1 q11EdgeS005G023082F03AtanH5 q11EdgeS005G023082F03AtanH4 q11EdgeS005G023082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_849ca0c8fd202b9b : q11EdgeS005G023082F03AtanH3 = N3.frac (144605679727761052166390002568850937580442616155535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanH3_exact : hsum (-q11EdgeS005G023082F03AtanDown ^ 2) 3 3 = q11EdgeS005G023082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge8 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (-891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F03AtanH3 = N3.frac (144605679727761052166390002568850937580442616155535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_849ca0c8fd202b9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F03AtanH4 = N3.frac (13290156148006043659830527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52e4119d7ce0db31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-891985306097473548601 : Int) * (13290156148006043659830527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-11854623999762390824970838580154480784957942727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH4) = N3.frac (-11854623999762390824970838580154480784957942727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-11854623999762390824970838580154480784957942727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144605679727761052166390002568850937580442616155535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH4)) = N3.frac (144605679727761052166390002568850937580442616155535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144605679727761052166390002568850937580442616155535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144605679727761052166390002568850937580442616155535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH4)) = q11EdgeS005G023082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F03AtanDown ^ 2) 3 2 q11EdgeS005G023082F03AtanH4 q11EdgeS005G023082F03AtanH3 q11EdgeS005G023082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cb3b30953cdf7d03 : q11EdgeS005G023082F03AtanH2 = N3.frac (1223780085183943339563412948481222667459045373468304402371964906852797222093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanH2_exact : hsum (-q11EdgeS005G023082F03AtanDown ^ 2) 2 4 = q11EdgeS005G023082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge8 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (-891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F03AtanH2 = N3.frac (1223780085183943339563412948481222667459045373468304402371964906852797222093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb3b30953cdf7d03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F03AtanH3 = N3.frac (144605679727761052166390002568850937580442616155535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_849ca0c8fd202b9b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-891985306097473548601 : Int) * (144605679727761052166390002568850937580442616155535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-128986141495400167562443906723972801880193413299907121261638128597656535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH3) = N3.frac (-128986141495400167562443906723972801880193413299907121261638128597656535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-128986141495400167562443906723972801880193413299907121261638128597656535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223780085183943339563412948481222667459045373468304402371964906852797222093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH3)) = N3.frac (1223780085183943339563412948481222667459045373468304402371964906852797222093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223780085183943339563412948481222667459045373468304402371964906852797222093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223780085183943339563412948481222667459045373468304402371964906852797222093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH3)) = q11EdgeS005G023082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F03AtanDown ^ 2) 2 3 q11EdgeS005G023082F03AtanH3 q11EdgeS005G023082F03AtanH2 q11EdgeS005G023082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_47d2028df32321d0 : q11EdgeS005G023082F03AtanH1 = N3.frac (2465973432634772353212612824799443542151680913325200467384794325826305763468507278143082730585303387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanH1_exact : hsum (-q11EdgeS005G023082F03AtanDown ^ 2) 1 5 = q11EdgeS005G023082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge8 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (-891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F03AtanH1 = N3.frac (2465973432634772353212612824799443542151680913325200467384794325826305763468507278143082730585303387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47d2028df32321d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F03AtanH2 = N3.frac (1223780085183943339563412948481222667459045373468304402371964906852797222093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb3b30953cdf7d03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-891985306097473548601 : Int) * (1223780085183943339563412948481222667459045373468304402371964906852797222093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1091593853878791953637245826389150214442809996733481904038731208358019808132557133438479826441893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH2) = N3.frac (-1091593853878791953637245826389150214442809996733481904038731208358019808132557133438479826441893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1091593853878791953637245826389150214442809996733481904038731208358019808132557133438479826441893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465973432634772353212612824799443542151680913325200467384794325826305763468507278143082730585303387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH2)) = N3.frac (2465973432634772353212612824799443542151680913325200467384794325826305763468507278143082730585303387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465973432634772353212612824799443542151680913325200467384794325826305763468507278143082730585303387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465973432634772353212612824799443542151680913325200467384794325826305763468507278143082730585303387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH2)) = q11EdgeS005G023082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F03AtanDown ^ 2) 1 4 q11EdgeS005G023082F03AtanH2 q11EdgeS005G023082F03AtanH1 q11EdgeS005G023082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f978111194d83150 : q11EdgeS005G023082F03AtanH0 = N3.frac (8945296215504001298172804538174394447761190396697189056080204253630599069573990899861543730399944136525076789104700990136253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanH0_exact : hsum (-q11EdgeS005G023082F03AtanDown ^ 2) 0 6 = q11EdgeS005G023082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge8 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (-891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082F03AtanH0 = N3.frac (8945296215504001298172804538174394447761190396697189056080204253630599069573990899861543730399944136525076789104700990136253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f978111194d83150
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G023082F03AtanH1 = N3.frac (2465973432634772353212612824799443542151680913325200467384794325826305763468507278143082730585303387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47d2028df32321d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-891985306097473548601 : Int) * (2465973432634772353212612824799443542151680913325200467384794325826305763468507278143082730585303387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2199612067136964984955392816041696791240175456070415878030416782744940714363839530177418715733449400327701780869074411587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH1) = N3.frac (-2199612067136964984955392816041696791240175456070415878030416782744940714363839530177418715733449400327701780869074411587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2199612067136964984955392816041696791240175456070415878030416782744940714363839530177418715733449400327701780869074411587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945296215504001298172804538174394447761190396697189056080204253630599069573990899861543730399944136525076789104700990136253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH1)) = N3.frac (8945296215504001298172804538174394447761190396697189056080204253630599069573990899861543730399944136525076789104700990136253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945296215504001298172804538174394447761190396697189056080204253630599069573990899861543730399944136525076789104700990136253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945296215504001298172804538174394447761190396697189056080204253630599069573990899861543730399944136525076789104700990136253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G023082F03AtanDown ^ 2)) * q11EdgeS005G023082F03AtanH1)) = q11EdgeS005G023082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G023082F03AtanDown ^ 2) 0 5 q11EdgeS005G023082F03AtanH1 q11EdgeS005G023082F03AtanH0 q11EdgeS005G023082F03AtanH1_exact hBridge33
theorem q11EdgeS005G023082F03AtanP0_exact : (q11EdgeS005G023082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G023082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_055abd525fcca504 : q11EdgeS005G023082F03AtanP1 = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanP1_exact : (q11EdgeS005G023082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G023082F03AtanP1 = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_055abd525fcca504
  have hBridge2 : q11EdgeS005G023082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge10 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (891985306097473548601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F03AtanP0 * (q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (891985306097473548601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (891985306097473548601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F03AtanP0 * (q11EdgeS005G023082F03AtanDown ^ 2)) = q11EdgeS005G023082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F03AtanDown ^ 2) 0 q11EdgeS005G023082F03AtanP0 q11EdgeS005G023082F03AtanP1 q11EdgeS005G023082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5aeeeb865ec4aaca : q11EdgeS005G023082F03AtanP2 = N3.frac (795637786293803582161038806488871509057201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanP2_exact : (q11EdgeS005G023082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G023082F03AtanP2 = N3.frac (795637786293803582161038806488871509057201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5aeeeb865ec4aaca
  have hBridge2 : q11EdgeS005G023082F03AtanP1 = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_055abd525fcca504
  have hBridge3 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge10 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (891985306097473548601 : Int) * (891985306097473548601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (795637786293803582161038806488871509057201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F03AtanP1 * (q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (795637786293803582161038806488871509057201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (795637786293803582161038806488871509057201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (795637786293803582161038806488871509057201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F03AtanP1 * (q11EdgeS005G023082F03AtanDown ^ 2)) = q11EdgeS005G023082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F03AtanDown ^ 2) 1 q11EdgeS005G023082F03AtanP1 q11EdgeS005G023082F03AtanP2 q11EdgeS005G023082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1f2c1ded09a52085 : q11EdgeS005G023082F03AtanP3 = N3.frac (709697214349994632568911456214772751314009256692237293362525801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanP3_exact : (q11EdgeS005G023082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G023082F03AtanP3 = N3.frac (709697214349994632568911456214772751314009256692237293362525801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f2c1ded09a52085
  have hBridge2 : q11EdgeS005G023082F03AtanP2 = N3.frac (795637786293803582161038806488871509057201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5aeeeb865ec4aaca
  have hBridge3 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge10 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (795637786293803582161038806488871509057201 : Int) * (891985306097473548601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (709697214349994632568911456214772751314009256692237293362525801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F03AtanP2 * (q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (709697214349994632568911456214772751314009256692237293362525801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (709697214349994632568911456214772751314009256692237293362525801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (709697214349994632568911456214772751314009256692237293362525801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F03AtanP2 * (q11EdgeS005G023082F03AtanDown ^ 2)) = q11EdgeS005G023082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F03AtanDown ^ 2) 2 q11EdgeS005G023082F03AtanP2 q11EdgeS005G023082F03AtanP3 q11EdgeS005G023082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_46cfa8700578a90d : q11EdgeS005G023082F03AtanP4 = N3.frac (633039486978504259345276567800434602610304784186834397838939021851876959375889954401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanP4_exact : (q11EdgeS005G023082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G023082F03AtanP4 = N3.frac (633039486978504259345276567800434602610304784186834397838939021851876959375889954401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_46cfa8700578a90d
  have hBridge2 : q11EdgeS005G023082F03AtanP3 = N3.frac (709697214349994632568911456214772751314009256692237293362525801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f2c1ded09a52085
  have hBridge3 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge10 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (709697214349994632568911456214772751314009256692237293362525801 : Int) * (891985306097473548601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (633039486978504259345276567800434602610304784186834397838939021851876959375889954401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F03AtanP3 * (q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (633039486978504259345276567800434602610304784186834397838939021851876959375889954401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (633039486978504259345276567800434602610304784186834397838939021851876959375889954401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (633039486978504259345276567800434602610304784186834397838939021851876959375889954401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F03AtanP3 * (q11EdgeS005G023082F03AtanDown ^ 2)) = q11EdgeS005G023082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F03AtanDown ^ 2) 3 q11EdgeS005G023082F03AtanP3 q11EdgeS005G023082F03AtanP4 q11EdgeS005G023082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4861906cdb27e3df : q11EdgeS005G023082F03AtanP5 = N3.frac (564661920564308742394751220549677729913623245582615106372549981063979548400007099821499943803933547343001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanP5_exact : (q11EdgeS005G023082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G023082F03AtanP5 = N3.frac (564661920564308742394751220549677729913623245582615106372549981063979548400007099821499943803933547343001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4861906cdb27e3df
  have hBridge2 : q11EdgeS005G023082F03AtanP4 = N3.frac (633039486978504259345276567800434602610304784186834397838939021851876959375889954401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_46cfa8700578a90d
  have hBridge3 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge10 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (633039486978504259345276567800434602610304784186834397838939021851876959375889954401 : Int) * (891985306097473548601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (564661920564308742394751220549677729913623245582615106372549981063979548400007099821499943803933547343001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F03AtanP4 * (q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (564661920564308742394751220549677729913623245582615106372549981063979548400007099821499943803933547343001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (564661920564308742394751220549677729913623245582615106372549981063979548400007099821499943803933547343001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (564661920564308742394751220549677729913623245582615106372549981063979548400007099821499943803933547343001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F03AtanP4 * (q11EdgeS005G023082F03AtanDown ^ 2)) = q11EdgeS005G023082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F03AtanDown ^ 2) 4 q11EdgeS005G023082F03AtanP4 q11EdgeS005G023082F03AtanP5 q11EdgeS005G023082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a11898c2d9f4109 : q11EdgeS005G023082F03AtanP6 = N3.frac (503670136056142227420716489803661750341941666421344990898241936991329538448863583537891296586130502427503719385218342390691601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanP6_exact : (q11EdgeS005G023082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G023082F03AtanP6 = N3.frac (503670136056142227420716489803661750341941666421344990898241936991329538448863583537891296586130502427503719385218342390691601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a11898c2d9f4109
  have hBridge2 : q11EdgeS005G023082F03AtanP5 = N3.frac (564661920564308742394751220549677729913623245582615106372549981063979548400007099821499943803933547343001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4861906cdb27e3df
  have hBridge3 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29866123051 : Int) * (-29866123051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (891985306097473548601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G023082F03AtanDown ^ 2) = (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanDown) := pow_two q11EdgeS005G023082F03AtanDown
  have hBridge10 : (q11EdgeS005G023082F03AtanDown ^ 2) = N3.frac (891985306097473548601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (564661920564308742394751220549677729913623245582615106372549981063979548400007099821499943803933547343001 : Int) * (891985306097473548601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (503670136056142227420716489803661750341941666421344990898241936991329538448863583537891296586130502427503719385218342390691601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G023082F03AtanP5 * (q11EdgeS005G023082F03AtanDown ^ 2)) = N3.frac (503670136056142227420716489803661750341941666421344990898241936991329538448863583537891296586130502427503719385218342390691601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (503670136056142227420716489803661750341941666421344990898241936991329538448863583537891296586130502427503719385218342390691601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (503670136056142227420716489803661750341941666421344990898241936991329538448863583537891296586130502427503719385218342390691601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082F03AtanP5 * (q11EdgeS005G023082F03AtanDown ^ 2)) = q11EdgeS005G023082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082F03AtanDown ^ 2) 5 q11EdgeS005G023082F03AtanP5 q11EdgeS005G023082F03AtanP6 q11EdgeS005G023082F03AtanP5_exact hBridge19
def q11EdgeS005G023082F03AtanSeries : QI := ⟨((-4198716791462377666584308579985364504477074010820821309288761351663348111395748366144373749499842027356766529282734929643306098822509976968480243654212551561779 : Rat) / (45045 * 2 ^ 520)), ((-4198716791321758503031078977297053533894105723513123331696383041203162467873574171010658564703767606426877061304460588579213475085045124669512173876455421652429 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G023082F03AtanShifted : QI := ⟨((3211786609824367339433219602671637192058659547941653036656812096690677493693931860196482451417928931266876377075724018792720540147783658539929490036133330907621454401411097149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3211786609837777827930234069270996159381421847365091999122506526427305152126734804537448483206966811000701122920743317488575197901164825718011978070115070536402524834491129283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G023082F03AtanPositive : QI := ⟨((19949586368622719102042734558594402297548010966566834558765275800245312002057966848071157464492920540485975703077109776921654017558567269689091793908499873607082394897654882877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19949586368636129590613473965160102120138145330937073123136769550463944587211907222250068669711482702882158899576539251996939520655211408566479377603036317000907057093366635971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G023082F03AtanValue : QI := ⟨((743805359205 : Rat) / 549755813888), ((371902679603 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a84b2e551b47d4c2 : q11EdgeS005G023082F03AtanSeries.lo = N3.frac (-4198716791462377666584308579985364504477074010820821309288761351663348111395748366144373749499842027356766529282734929643306098822509976968480243654212551561779) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_57799ffd3bb4840e : q11EdgeS005G023082F03AtanSeries.hi = N3.frac (-4198716791321758503031078977297053533894105723513123331696383041203162467873574171010658564703767606426877061304460588579213475085045124669512173876455421652429) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanSeries_exact : atser q11EdgeS005G023082F03AtanRatio = q11EdgeS005G023082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G023082F03AtanRatio q11EdgeS005G023082F03AtanDown q11EdgeS005G023082F03AtanUp q11EdgeS005G023082F03AtanH0 q11EdgeS005G023082F03AtanP6 q11EdgeS005G023082F03AtanSeries
    q11EdgeS005G023082F03AtanDown_exact q11EdgeS005G023082F03AtanUp_exact q11EdgeS005G023082F03AtanH0_exact q11EdgeS005G023082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F03AtanDown = N3.frac (-29866123051) (1099511627776) := by simp only [q11EdgeS005G023082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G023082F03AtanUp = N3.frac (-14933061525) (549755813888) := by simp only [q11EdgeS005G023082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G023082F03AtanH0 = N3.frac (8945296215504001298172804538174394447761190396697189056080204253630599069573990899861543730399944136525076789104700990136253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f978111194d83150
  have hBridge7 : q11EdgeS005G023082F03AtanP6 = N3.frac (503670136056142227420716489803661750341941666421344990898241936991329538448863583537891296586130502427503719385218342390691601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7a11898c2d9f4109
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-29866123051 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G023082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-29866123051 : Int) * (8945296215504001298172804538174394447761190396697189056080204253630599069573990899861543730399944136525076789104700990136253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-267161317499887116754092721798887691474246903849997752334701919964145085310742922364419083914942301024983886930624975893970869354067903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanH0) = N3.frac (-267161317499887116754092721798887691474246903849997752334701919964145085310742922364419083914942301024983886930624975893970869354067903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G023082F03AtanDown) = N3.frac (29866123051) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-29866123051) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (29866123051 : Int) * (503670136056142227420716489803661750341941666421344990898241936991329538448863583537891296586130502427503719385218342390691601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15042674260566655608504345031060948666094471135603884311089368709751636715404795457055479384903309805444280289919105084342644872458194651 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G023082F03AtanDown) * q11EdgeS005G023082F03AtanP6) = N3.frac (15042674260566655608504345031060948666094471135603884311089368709751636715404795457055479384903309805444280289919105084342644872458194651) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (15042674260566655608504345031060948666094471135603884311089368709751636715404795457055479384903309805444280289919105084342644872458194651 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15042674260566655608504345031060948666094471135603884311089368709751636715404795457055479384903309805444280289919105084342644872458194651 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G023082F03AtanDown) * q11EdgeS005G023082F03AtanP6) / (13 : Rat)) = N3.frac (15042674260566655608504345031060948666094471135603884311089368709751636715404795457055479384903309805444280289919105084342644872458194651) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-267161317499887116754092721798887691474246903849997752334701919964145085310742922364419083914942301024983886930624975893970869354067903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15042674260566655608504345031060948666094471135603884311089368709751636715404795457055479384903309805444280289919105084342644872458194651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4198716791462377666584308579985364504477074010820821309288761351663348111395748366144373749499842027356766529282734929643306098822509976968480243654212551561779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanH0) - (((-q11EdgeS005G023082F03AtanDown) * q11EdgeS005G023082F03AtanP6) / (13 : Rat))) = N3.frac (-4198716791462377666584308579985364504477074010820821309288761351663348111395748366144373749499842027356766529282734929643306098822509976968480243654212551561779) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-267161317499887116754092721798887691474246903849997752334701919964145085310742922364419083914942301024983886930624975893970869354067903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15042674260566655608504345031060948666094471135603884311089368709751636715404795457055479384903309805444280289919105084342644872458194651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4198716791462377666480062847359637581110138899755568935032726666693613193119899040985794907062086794839372057145354992691577236413370578733985714688077262630349 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanH0) + (((-q11EdgeS005G023082F03AtanDown) * q11EdgeS005G023082F03AtanP6) / (13 : Rat))) = N3.frac (-4198716791462377666480062847359637581110138899755568935032726666693613193119899040985794907062086794839372057145354992691577236413370578733985714688077262630349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-14933061525 : Int) * 1099511627776 - (-29866123051 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G023082F03AtanUp - q11EdgeS005G023082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-4198716791462377666480062847359637581110138899755568935032726666693613193119899040985794907062086794839372057145354992691577236413370578733985714688077262630349 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4198716791321758503031078977297053533894105723513123331696383041203162467873574171010658564703767606426877061304460588579213475085045124669512173876455421652429 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanH0) + (((-q11EdgeS005G023082F03AtanDown) * q11EdgeS005G023082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G023082F03AtanUp - q11EdgeS005G023082F03AtanDown)) = N3.frac (-4198716791321758503031078977297053533894105723513123331696383041203162467873574171010658564703767606426877061304460588579213475085045124669512173876455421652429) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G023082F03AtanSeries.lo = N3.frac (-4198716791462377666584308579985364504477074010820821309288761351663348111395748366144373749499842027356766529282734929643306098822509976968480243654212551561779) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a84b2e551b47d4c2
  have hBridge53 : q11EdgeS005G023082F03AtanSeries.hi = N3.frac (-4198716791321758503031078977297053533894105723513123331696383041203162467873574171010658564703767606426877061304460588579213475085045124669512173876455421652429) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57799ffd3bb4840e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-4198716791462377666584308579985364504477074010820821309288761351663348111395748366144373749499842027356766529282734929643306098822509976968480243654212551561779 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4198716791462377666584308579985364504477074010820821309288761351663348111395748366144373749499842027356766529282734929643306098822509976968480243654212551561779 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanH0) - (((-q11EdgeS005G023082F03AtanDown) * q11EdgeS005G023082F03AtanP6) / (13 : Rat))) = q11EdgeS005G023082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-4198716791321758503031078977297053533894105723513123331696383041203162467873574171010658564703767606426877061304460588579213475085045124669512173876455421652429 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4198716791321758503031078977297053533894105723513123331696383041203162467873574171010658564703767606426877061304460588579213475085045124669512173876455421652429 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G023082F03AtanDown * q11EdgeS005G023082F03AtanH0) + (((-q11EdgeS005G023082F03AtanDown) * q11EdgeS005G023082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G023082F03AtanUp - q11EdgeS005G023082F03AtanDown)) = q11EdgeS005G023082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_91a4c7f2bea96e04 : q11EdgeS005G023082F03AtanShifted.lo = N3.frac (3211786609824367339433219602671637192058659547941653036656812096690677493693931860196482451417928931266876377075724018792720540147783658539929490036133330907621454401411097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed4fd2c2e8360fc9 : q11EdgeS005G023082F03AtanShifted.hi = N3.frac (3211786609837777827930234069270996159381421847365091999122506526427305152126734804537448483206966811000701122920743317488575197901164825718011978070115070536402524834491129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanShifted_exact : atanS q11EdgeS005G023082F03AtanReduced = q11EdgeS005G023082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G023082F03AtanReduced q11EdgeS005G023082F03AtanRatio q11EdgeS005G023082F03AtanIndex q11EdgeS005G023082F03AtanSeries q11EdgeS005G023082F03AtanShifted
    q11EdgeS005G023082F03AtanIndex_exact q11EdgeS005G023082F03AtanRatio_exact q11EdgeS005G023082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082F03AtanSeries.lo = N3.frac (-4198716791462377666584308579985364504477074010820821309288761351663348111395748366144373749499842027356766529282734929643306098822509976968480243654212551561779) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a84b2e551b47d4c2
  have hBridge9 : q11EdgeS005G023082F03AtanSeries.hi = N3.frac (-4198716791321758503031078977297053533894105723513123331696383041203162467873574171010658564703767606426877061304460588579213475085045124669512173876455421652429) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_57799ffd3bb4840e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4198716791462377666584308579985364504477074010820821309288761351663348111395748366144373749499842027356766529282734929643306098822509976968480243654212551561779 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3211786609824367339433219602671637192058659547941653036656812096690677493693931860196482451417928931266876377075724018792720540147783658539929490036133330907621454401411097149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G023082F03AtanSeries.lo) = N3.frac (3211786609824367339433219602671637192058659547941653036656812096690677493693931860196482451417928931266876377075724018792720540147783658539929490036133330907621454401411097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4198716791321758503031078977297053533894105723513123331696383041203162467873574171010658564703767606426877061304460588579213475085045124669512173876455421652429 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3211786609837777827930234069270996159381421847365091999122506526427305152126734804537448483206966811000701122920743317488575197901164825718011978070115070536402524834491129283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G023082F03AtanSeries.hi) = N3.frac (3211786609837777827930234069270996159381421847365091999122506526427305152126734804537448483206966811000701122920743317488575197901164825718011978070115070536402524834491129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G023082F03AtanShifted.lo = N3.frac (3211786609824367339433219602671637192058659547941653036656812096690677493693931860196482451417928931266876377075724018792720540147783658539929490036133330907621454401411097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91a4c7f2bea96e04
  have hBridge21 : q11EdgeS005G023082F03AtanShifted.hi = N3.frac (3211786609837777827930234069270996159381421847365091999122506526427305152126734804537448483206966811000701122920743317488575197901164825718011978070115070536402524834491129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed4fd2c2e8360fc9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3211786609824367339433219602671637192058659547941653036656812096690677493693931860196482451417928931266876377075724018792720540147783658539929490036133330907621454401411097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3211786609824367339433219602671637192058659547941653036656812096690677493693931860196482451417928931266876377075724018792720540147783658539929490036133330907621454401411097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G023082F03AtanSeries.lo) = q11EdgeS005G023082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3211786609837777827930234069270996159381421847365091999122506526427305152126734804537448483206966811000701122920743317488575197901164825718011978070115070536402524834491129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3211786609837777827930234069270996159381421847365091999122506526427305152126734804537448483206966811000701122920743317488575197901164825718011978070115070536402524834491129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G023082F03AtanSeries.hi) = q11EdgeS005G023082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G023082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9acf452279a4890b : q11EdgeS005G023082F03AtanPositive.lo = N3.frac (19949586368622719102042734558594402297548010966566834558765275800245312002057966848071157464492920540485975703077109776921654017558567269689091793908499873607082394897654882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_659aed1de616c443 : q11EdgeS005G023082F03AtanPositive.hi = N3.frac (19949586368636129590613473965160102120138145330937073123136769550463944587211907222250068669711482702882158899576539251996939520655211408566479377603036317000907057093366635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082F03AtanPositive_exact : atanP q11EdgeS005G023082F03AtanMagnitude = q11EdgeS005G023082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082F03AtanMagnitude q11EdgeS005G023082F03AtanReduced q11EdgeS005G023082F03AtanShifted q11EdgeS005G023082F03AtanPositive
    q11EdgeS005G023082F03AtanReduced_exact q11EdgeS005G023082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F03AtanMagnitude = N3.frac (40227049060170265783447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8903609321450000000000 < (40227049060170265783447 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G023082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G023082F03AtanShifted.lo = N3.frac (3211786609824367339433219602671637192058659547941653036656812096690677493693931860196482451417928931266876377075724018792720540147783658539929490036133330907621454401411097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91a4c7f2bea96e04
  have hBridge24 : q11EdgeS005G023082F03AtanShifted.hi = N3.frac (3211786609837777827930234069270996159381421847365091999122506526427305152126734804537448483206966811000701122920743317488575197901164825718011978070115070536402524834491129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed4fd2c2e8360fc9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3211786609837777827930234069270996159381421847365091999122506526427305152126734804537448483206966811000701122920743317488575197901164825718011978070115070536402524834491129283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19949586368622719102042734558594402297548010966566834558765275800245312002057966848071157464492920540485975703077109776921654017558567269689091793908499873607082394897654882877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082F03AtanShifted.hi) = N3.frac (19949586368622719102042734558594402297548010966566834558765275800245312002057966848071157464492920540485975703077109776921654017558567269689091793908499873607082394897654882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3211786609824367339433219602671637192058659547941653036656812096690677493693931860196482451417928931266876377075724018792720540147783658539929490036133330907621454401411097149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19949586368636129590613473965160102120138145330937073123136769550463944587211907222250068669711482702882158899576539251996939520655211408566479377603036317000907057093366635971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082F03AtanShifted.lo) = N3.frac (19949586368636129590613473965160102120138145330937073123136769550463944587211907222250068669711482702882158899576539251996939520655211408566479377603036317000907057093366635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G023082F03AtanPositive.lo = N3.frac (19949586368622719102042734558594402297548010966566834558765275800245312002057966848071157464492920540485975703077109776921654017558567269689091793908499873607082394897654882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9acf452279a4890b
  have hBridge46 : q11EdgeS005G023082F03AtanPositive.hi = N3.frac (19949586368636129590613473965160102120138145330937073123136769550463944587211907222250068669711482702882158899576539251996939520655211408566479377603036317000907057093366635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_659aed1de616c443
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19949586368622719102042734558594402297548010966566834558765275800245312002057966848071157464492920540485975703077109776921654017558567269689091793908499873607082394897654882877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19949586368622719102042734558594402297548010966566834558765275800245312002057966848071157464492920540485975703077109776921654017558567269689091793908499873607082394897654882877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082F03AtanShifted.hi) = q11EdgeS005G023082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19949586368636129590613473965160102120138145330937073123136769550463944587211907222250068669711482702882158899576539251996939520655211408566479377603036317000907057093366635971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19949586368636129590613473965160102120138145330937073123136769550463944587211907222250068669711482702882158899576539251996939520655211408566479377603036317000907057093366635971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082F03AtanShifted.lo) = q11EdgeS005G023082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G023082F03AtanValue_exact : atanI q11EdgeS005G023082F03AtanArgument = q11EdgeS005G023082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G023082F03AtanArgument q11EdgeS005G023082F03AtanMagnitude q11EdgeS005G023082F03AtanPositive q11EdgeS005G023082F03AtanValue
    q11EdgeS005G023082F03AtanMagnitude_exact q11EdgeS005G023082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F03AtanArgument = N3.frac (40227049060170265783447) (8903609321450000000000) := by simp only [q11EdgeS005G023082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8903609321450000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8903609321450000000000 ≤ (40227049060170265783447 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G023082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G023082F03AtanPositive.lo = N3.frac (19949586368622719102042734558594402297548010966566834558765275800245312002057966848071157464492920540485975703077109776921654017558567269689091793908499873607082394897654882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9acf452279a4890b
  have hBridge10 : q11EdgeS005G023082F03AtanPositive.hi = N3.frac (19949586368636129590613473965160102120138145330937073123136769550463944587211907222250068669711482702882158899576539251996939520655211408566479377603036317000907057093366635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_659aed1de616c443
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1487610718410 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19949586368622719102042734558594402297548010966566834558765275800245312002057966848071157464492920540485975703077109776921654017558567269689091793908499873607082394897654882877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9778466456378087579673276461181373855964076645567577119986154758412263853569981072692562173974337788892546237621676593799110706003426356352095319962449936072957197164899991552 rfl
  have hInt13 : (19949586368622719102042734558594402297548010966566834558765275800245312002057966848071157464492920540485975703077109776921654017558567269689091793908499873607082394897654882877 : Int) * 1099511627776 < ((1487610718410 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4966521536890083473801136528178546525195787450833408224241331209176770832334875459779127956907697486993622831030917746061908426107514396656623032563894255927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G023082F03AtanPositive.lo) = N3.frac (1487610718410) 1099511627776 := root129_rdn_cert (1487610718410 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1487610718412 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19949586368636129590613473965160102120138145330937073123136769550463944587211907222250068669711482702882158899576539251996939520655211408566479377603036317000907057093366635971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9778466580795045163159737296494504922080313590717043451258138378307141521566303241448141069562145505592944364309465911664377353978713029774577801133941901213317128443444330495 rfl
  have hInt17 : (19949586368636129590613473965160102120138145330937073123136769550463944587211907222250068669711482702882158899576539251996939520655211408566479377603036317000907057093366635971 : Int) * 1099511627776 ≤ (1487610718412 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4966521412473125890314675692865415459079550505683941892969347589281893164338553291023549061319889770293224704343128428196641778132227723234140551392402290786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G023082F03AtanPositive.hi) = N3.frac (1487610718412) 1099511627776 := root129_rup_cert (1487610718412 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G023082F03AtanValue.lo = N3.frac (743805359205) (549755813888) := by simp only [q11EdgeS005G023082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G023082F03AtanValue.hi = N3.frac (371902679603) (274877906944) := by simp only [q11EdgeS005G023082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1487610718410 : Int) * 549755813888 = (743805359205 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G023082F03AtanPositive.lo) = q11EdgeS005G023082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1487610718412 : Int) * 274877906944 = (371902679603 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G023082F03AtanPositive.hi) = q11EdgeS005G023082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G023082F03 : EV := ⟨⟨((2653932752247 : Rat) / 1099511627776), ((1326966376127 : Rat) / 549755813888)⟩, ⟨((2957198396609 : Rat) / 2199023255552), ((2957198396611 : Rat) / 2199023255552)⟩, ⟨((743805359205 : Rat) / 549755813888), ((371902679603 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G023082F03AtU_exact : edge q11EdgeS005G023082F03U q11EdgeS005G023082Y = q11EdgeS005G023082F03 := by
  refine q11Edge082_exact q11EdgeS005G023082F03U q11EdgeS005G023082Y q11EdgeS005G023082F03LogArgument q11EdgeS005G023082F03AtanArgument q11EdgeS005G023082F03LogValue q11EdgeS005G023082F03AtanValue q11EdgeS005G023082F03
    q11EdgeS005G023082F03LogArgument_exact q11EdgeS005G023082F03AtanArgument_exact q11EdgeS005G023082F03LogValue_exact q11EdgeS005G023082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G023082F03U = N3.frac (120681147180510797350341) (32210325147922502045000) := by simp only [q11EdgeS005G023082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (32210325147922502045000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 32210325147922502045000 ≤ (120681147180510797350341 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G023082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 6442065029584500409 ≤ (5342165592870000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G023082F03LogValue.lo = N3.frac (2957198396609) (1099511627776) := by simp only [q11EdgeS005G023082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G023082F03LogValue.hi = N3.frac (2957198396611) (1099511627776) := by simp only [q11EdgeS005G023082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2957198396609 : Int) * (2199023255552 : Int) = (2957198396609 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.lo) = N3.frac (2957198396609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2957198396611 : Int) * (2199023255552 : Int) = (2957198396611 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.hi) = N3.frac (2957198396611) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G023082F03AtanValue.lo = N3.frac (743805359205) (549755813888) := by simp only [q11EdgeS005G023082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G023082F03AtanValue.hi = N3.frac (371902679603) (274877906944) := by simp only [q11EdgeS005G023082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2957198396609 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (758175141057 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.lo) - (1 : Rat)) = N3.frac (758175141057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (120681147180510797350341 : Int) * (758175141057 : Int) * (70831254069172996416393277603840000 : Int) = (91497445786504351622406329522050437 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.lo) - (1 : Rat))) = N3.frac (91497445786504351622406329522050437) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5342165592870000000 : Int) * (743805359205 : Int) * (27668458620770701725153624064 : Int) = (31043214044822360444283984375 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G023082Y * q11EdgeS005G023082F03AtanValue.lo) = N3.frac (31043214044822360444283984375) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((91497445786504351622406329522050437 : Int) * 27668458620770701725153624064 + (31043214044822360444283984375 : Int) * 70831254069172996416393277603840000) * (70831254069172996416393277603840000 : Int) = (170968073741249594359773329522050437 : Int) * 70831254069172996416393277603840000 * 27668458620770701725153624064 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F03AtanValue.lo)) = N3.frac (170968073741249594359773329522050437) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2957198396611 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (758175141059 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.hi) - (1 : Rat)) = N3.frac (758175141059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (120681147180510797350341 : Int) * (758175141059 : Int) * (70831254069172996416393277603840000 : Int) = (91497445786745713916767351116751119 : Int) * 32210325147922502045000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.hi) - (1 : Rat))) = N3.frac (91497445786745713916767351116751119) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13834229310385350862576812032 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5342165592870000000 : Int) * (371902679603 : Int) * (13834229310385350862576812032 : Int) = (15521607022432048056489140625 : Int) * 6442065029584500409 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G023082Y * q11EdgeS005G023082F03AtanValue.hi) = N3.frac (15521607022432048056489140625) (13834229310385350862576812032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13834229310385350862576812032 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (70831254069172996416393277603840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((91497445786745713916767351116751119 : Int) * 13834229310385350862576812032 + (15521607022432048056489140625 : Int) * 70831254069172996416393277603840000) * (70831254069172996416393277603840000 : Int) = (170968073741597799965991751116751119 : Int) * 70831254069172996416393277603840000 * 13834229310385350862576812032 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F03AtanValue.hi)) = N3.frac (170968073741597799965991751116751119) (70831254069172996416393277603840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (70831254069172996416393277603840000 : Nat) := by decide +kernel
  have hInt79 : (2653932752247 : Int) * 70831254069172996416393277603840000 ≤ (170968073741249594359773329522050437 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (170968073741249594359773329522050437 : Int) * 1099511627776 < ((2653932752247 : Int)+1) * 70831254069172996416393277603840000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F03AtanValue.lo))) = N3.frac (2653932752247) 1099511627776 := root129_rdn_cert (2653932752247 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (70831254069172996416393277603840000 : Nat) := by decide +kernel
  have hInt83 : ((2653932752254 : Int)-1) * 70831254069172996416393277603840000 < (170968073741597799965991751116751119 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (170968073741597799965991751116751119 : Int) * 1099511627776 ≤ (2653932752254 : Int) * 70831254069172996416393277603840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F03AtanValue.hi))) = N3.frac (2653932752254) 1099511627776 := root129_rup_cert (2653932752254 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G023082F03.g.lo = N3.frac (2653932752247) (1099511627776) := by simp only [q11EdgeS005G023082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2653932752247 : Int) * 1099511627776 = (2653932752247 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F03AtanValue.lo))) = q11EdgeS005G023082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G023082F03.g.hi = N3.frac (1326966376127) (549755813888) := by simp only [q11EdgeS005G023082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2653932752254 : Int) * 549755813888 = (1326966376127 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G023082Y * q11EdgeS005G023082F03AtanValue.hi))) = q11EdgeS005G023082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G023082F03.l.lo = N3.frac (2957198396609) (2199023255552) := by simp only [q11EdgeS005G023082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2957198396609 : Int) * 2199023255552 = (2957198396609 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.lo) = q11EdgeS005G023082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G023082F03.l.hi = N3.frac (2957198396611) (2199023255552) := by simp only [q11EdgeS005G023082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2957198396611 : Int) * 2199023255552 = (2957198396611 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G023082F03LogValue.hi) = q11EdgeS005G023082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G023082F03.a.lo = N3.frac (743805359205) (549755813888) := by simp only [q11EdgeS005G023082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (743805359205 : Int) * 549755813888 = (743805359205 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G023082F03AtanValue.lo = q11EdgeS005G023082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G023082F03.a.hi = N3.frac (371902679603) (274877906944) := by simp only [q11EdgeS005G023082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (371902679603 : Int) * 274877906944 = (371902679603 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G023082F03AtanValue.hi = q11EdgeS005G023082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G023082F03_exact : edge (q11EdgeS005G023082X + frequencyEdge 3) q11EdgeS005G023082Y = q11EdgeS005G023082F03 := by
  rw [q11EdgeS005G023082F03U_exact]
  exact q11EdgeS005G023082F03AtU_exact

end Li2Lean.P0.Q11Data
end
