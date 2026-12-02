/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G004.Coordinates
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

def q11EdgeS005G004082F00U : Rat := ((985642978715362647909 : Rat) / 533749224457869205000)
def q11EdgeS005G004082F00LogArgument : Rat := ((1334071162109490293888134434027375902072281 : Rat) / 284888234609376841934138048887332025000000)
def q11EdgeS005G004082F00AtanArgument : Rat := ((985642978715362647909 : Rat) / 602145398237500000000)
theorem q11EdgeS005G004082F00U_exact : q11EdgeS005G004082X + frequencyEdge 0 = q11EdgeS005G004082F00U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 2 + (1 : Int) * 533749224457869205000) * (533749224457869205000 : Int) = (985642978715362647909 : Int) * 533749224457869205000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X + frequencyEdge 0) = N3.frac (985642978715362647909) (533749224457869205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082F00U = N3.frac (985642978715362647909) (533749224457869205000) := by simp only [q11EdgeS005G004082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (985642978715362647909 : Int) * 533749224457869205000 = (985642978715362647909 : Int) * 533749224457869205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X + frequencyEdge 0) = q11EdgeS005G004082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082F00LogArgument_exact : q11EdgeS005G004082F00U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082F00LogArgument := by
  have hBridge1 : q11EdgeS005G004082F00U = N3.frac (985642978715362647909) (533749224457869205000) := by simp only [q11EdgeS005G004082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (985642978715362647909 : Int) * (985642978715362647909 : Int) * (284888234609376841934138048887332025000000 : Int) = (971492081490892825781728184027375902072281 : Int) * 533749224457869205000 * 533749224457869205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F00U * q11EdgeS005G004082F00U) = N3.frac (971492081490892825781728184027375902072281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00U ^ 2) = (q11EdgeS005G004082F00U * q11EdgeS005G004082F00U) := pow_two q11EdgeS005G004082F00U
  have hBridge8 : (q11EdgeS005G004082F00U ^ 2) = N3.frac (971492081490892825781728184027375902072281) (284888234609376841934138048887332025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (120429079647500000 : Int) * (120429079647500000 : Int) * (11395529384375073677365521955493281 : Int) = (14503163224743898724256250000000000 : Int) * 106749844891573841 * 106749844891573841 := by decide +kernel
  have hBridge14 : (q11EdgeS005G004082Y * q11EdgeS005G004082Y) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G004082Y ^ 2) = (q11EdgeS005G004082Y * q11EdgeS005G004082Y) := pow_two q11EdgeS005G004082Y
  have hBridge16 : (q11EdgeS005G004082Y ^ 2) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := hBridge15.trans hBridge14
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((971492081490892825781728184027375902072281 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 284888234609376841934138048887332025000000) * (284888234609376841934138048887332025000000 : Int) = (1334071162109490293888134434027375902072281 : Int) * 284888234609376841934138048887332025000000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082F00U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (1334071162109490293888134434027375902072281) (284888234609376841934138048887332025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082F00LogArgument = N3.frac (1334071162109490293888134434027375902072281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1334071162109490293888134434027375902072281 : Int) * 284888234609376841934138048887332025000000 = (1334071162109490293888134434027375902072281 : Int) * 284888234609376841934138048887332025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082F00U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082F00AtanArgument_exact : q11EdgeS005G004082F00U / q11EdgeS005G004082Y = q11EdgeS005G004082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G004082F00U = N3.frac (985642978715362647909) (533749224457869205000) := by simp only [q11EdgeS005G004082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (985642978715362647909 : Int) * 106749844891573841 * (602145398237500000000 : Int) = (985642978715362647909 : Int) * 533749224457869205000 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F00U / q11EdgeS005G004082Y) = N3.frac (985642978715362647909) (602145398237500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082F00AtanArgument = N3.frac (985642978715362647909) (602145398237500000000) := by simp only [q11EdgeS005G004082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (985642978715362647909 : Int) * 602145398237500000000 = (985642978715362647909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082F00U / q11EdgeS005G004082Y) = q11EdgeS005G004082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082F00LogK : Int := 2
def q11EdgeS005G004082F00LogDown : Rat := ((1287194921397 : Rat) / 1099511627776)
def q11EdgeS005G004082F00LogUp : Rat := ((643597460699 : Rat) / 549755813888)
def q11EdgeS005G004082F00LogY : Rat := ((187683293621 : Rat) / 2386706549173)
theorem q11EdgeS005G004082F00LogK_exact : logRed q11EdgeS005G004082F00LogArgument = q11EdgeS005G004082F00LogK := by
  have hBridge1 : q11EdgeS005G004082F00LogArgument = N3.frac (1334071162109490293888134434027375902072281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (284888234609376841934138048887332025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-33925406874116468896416844404485904265879 : Int) * 1334071162109490293888134434027375902072281 + (158865482934549349868565792486949788467444 : Int) * 284888234609376841934138048887332025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082F00LogArgument.num = (1334071162109490293888134434027375902072281 : Int) ∧ q11EdgeS005G004082F00LogArgument.den = (284888234609376841934138048887332025000000 : Nat) := N3.canonical hInt2 (-33925406874116468896416844404485904265879) (158865482934549349868565792486949788467444) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1334071162109490293888134434027375902072281 := by decide +kernel
  have hInt6 : (1334071162109490293888134434027375902072281 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1334071162109490293888134434027375902072281 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 284888234609376841934138048887332025000000 := by decide +kernel
  have hInt9 : (284888234609376841934138048887332025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 284888234609376841934138048887332025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1139552938437507367736552195549328100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1334071162109490293888134434027375902072281 : Int) * 1 * (1139552938437507367736552195549328100000000 : Int) = (1334071162109490293888134434027375902072281 : Int) * 284888234609376841934138048887332025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082F00LogArgument / pow2z (2 : Int)) = N3.frac (1334071162109490293888134434027375902072281) (1139552938437507367736552195549328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1139552938437507367736552195549328100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1334071162109490293888134434027375902072281 : Int) * 3 ≤ (4 : Int) * 1139552938437507367736552195549328100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082F00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1139552938437507367736552195549328100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1139552938437507367736552195549328100000000 ≤ (1334071162109490293888134434027375902072281 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 137 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1334071162109490293888134434027375902072281 : Int) - (Nat.log2 284888234609376841934138048887332025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082F00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G004082F00LogDown_exact : rdn (q11EdgeS005G004082F00LogArgument / pow2z q11EdgeS005G004082F00LogK) = q11EdgeS005G004082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G004082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G004082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F00LogArgument = N3.frac (1334071162109490293888134434027375902072281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1139552938437507367736552195549328100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1334071162109490293888134434027375902072281 : Int) * 1 * (1139552938437507367736552195549328100000000 : Int) = (1334071162109490293888134434027375902072281 : Int) * 284888234609376841934138048887332025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F00LogArgument / pow2z q11EdgeS005G004082F00LogK) = N3.frac (1334071162109490293888134434027375902072281) (1139552938437507367736552195549328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1139552938437507367736552195549328100000000 : Nat) := by decide +kernel
  have hInt17 : (1287194921397 : Int) * 1139552938437507367736552195549328100000000 ≤ (1334071162109490293888134434027375902072281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1334071162109490293888134434027375902072281 : Int) * 1099511627776 < ((1287194921397 : Int)+1) * 1139552938437507367736552195549328100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082F00LogArgument / pow2z q11EdgeS005G004082F00LogK)) = N3.frac (1287194921397) 1099511627776 := root129_rdn_cert (1287194921397 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082F00LogDown = N3.frac (1287194921397) (1099511627776) := by simp only [q11EdgeS005G004082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1287194921397 : Int) * 1099511627776 = (1287194921397 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082F00LogArgument / pow2z q11EdgeS005G004082F00LogK)) = q11EdgeS005G004082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082F00LogUp_exact : rup (q11EdgeS005G004082F00LogArgument / pow2z q11EdgeS005G004082F00LogK) = q11EdgeS005G004082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G004082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G004082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F00LogArgument = N3.frac (1334071162109490293888134434027375902072281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (284888234609376841934138048887332025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1139552938437507367736552195549328100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1334071162109490293888134434027375902072281 : Int) * 1 * (1139552938437507367736552195549328100000000 : Int) = (1334071162109490293888134434027375902072281 : Int) * 284888234609376841934138048887332025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F00LogArgument / pow2z q11EdgeS005G004082F00LogK) = N3.frac (1334071162109490293888134434027375902072281) (1139552938437507367736552195549328100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1139552938437507367736552195549328100000000 : Nat) := by decide +kernel
  have hInt17 : ((1287194921398 : Int)-1) * 1139552938437507367736552195549328100000000 < (1334071162109490293888134434027375902072281 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1334071162109490293888134434027375902072281 : Int) * 1099511627776 ≤ (1287194921398 : Int) * 1139552938437507367736552195549328100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082F00LogArgument / pow2z q11EdgeS005G004082F00LogK)) = N3.frac (1287194921398) 1099511627776 := root129_rup_cert (1287194921398 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082F00LogUp = N3.frac (643597460699) (549755813888) := by simp only [q11EdgeS005G004082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1287194921398 : Int) * 549755813888 = (643597460699 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082F00LogArgument / pow2z q11EdgeS005G004082F00LogK)) = q11EdgeS005G004082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082F00LogY_exact : logCoordinate q11EdgeS005G004082F00LogDown = q11EdgeS005G004082F00LogY := by
  have hBridge1 : q11EdgeS005G004082F00LogDown = N3.frac (1287194921397) (1099511627776) := by simp only [q11EdgeS005G004082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1287194921397 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (187683293621 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082F00LogDown - (1 : Rat)) = N3.frac (187683293621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1287194921397 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2386706549173 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082F00LogDown + (1 : Rat)) = N3.frac (2386706549173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (187683293621 : Int) * 1099511627776 * (2386706549173 : Int) = (187683293621 : Int) * 1099511627776 * (2386706549173 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082F00LogDown - (1 : Rat)) / (q11EdgeS005G004082F00LogDown + (1 : Rat))) = N3.frac (187683293621) (2386706549173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082F00LogDown = ((q11EdgeS005G004082F00LogDown - (1 : Rat)) / (q11EdgeS005G004082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082F00LogDown = N3.frac (187683293621) (2386706549173) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (187683293621 : Int) * 2386706549173 = (187683293621 : Int) * 2386706549173 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082F00LogDown = q11EdgeS005G004082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082F00LogH0 : Rat := ((20825291409224679506977294030713474998389543102264954813426072467442261792967274374857608065257003086282357989464141748003559052 : Rat) / 20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785)
def q11EdgeS005G004082F00LogH1 : Rat := ((1220645830276017594777491466456817469022177008903712113865291434099344115559722940154049964321819587587 : Rat) / 3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665)
def q11EdgeS005G004082F00LogH2 : Rat := ((128662107290770478860880009508038169818645576803526514811893397795462722182752 : Rat) / 640467929416709046081775893403504976173131452132124314592071583185251885718385)
def q11EdgeS005G004082F00LogH3 : Rat := ((3227940982510974520289534528589609873814765539105215 : Rat) / 22486886814258528410194875005897367114671934983989413)
def q11EdgeS005G004082F00LogH4 : Rat := ((62977074838858027030447988 : Rat) / 563940447034663696831408971)
def q11EdgeS005G004082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082F00LogP1 : Rat := ((35225018704426499291641 : Rat) / 5696368151865289866983929)
def q11EdgeS005G004082F00LogP2 : Rat := ((1240801942727196730666775853352298274772472881 : Rat) / 32448610121585178081089285722795623542095144277041)
def q11EdgeS005G004082F00LogP3 : Rat := ((43707271641054242756864755883045298793315367086967572288192382487721 : Rat) / 184839229268891499590700113536365072488638225723556800748072606979870674089)
def q11EdgeS005G004082F00LogP4 : Rat := ((1539589461075585595783587952528925159847959643186322924621560306703945787972929139880440161 : Rat) / 1052912298822640065450584744205321079621929190085314096488261310996317571234613831831897654559715681)
def q11EdgeS005G004082F00LogP5 : Rat := ((54232067563525416383796555362621416074747576342713648659856565764841041880753842780025256850420666476097787994201 : Rat) / 5997776085720556009563251526485901922581087509833439996168807806514621205071114401605631993980435941843893728963875236290649)
def q11EdgeS005G004082F00LogP6 : Rat := ((1910325594304904438698692148035499690356363512595492360177581003628863140087769085291370958485241561119483847973679690772877720715773841 : Rat) / 34165540676717836010300287664683846248111416642642185487246896637736913550665505173216613181457203031189316556443308079019564777616349807631255979921)
theorem q11EdgeS005G004082F00LogH6_exact : hsum (q11EdgeS005G004082F00LogY ^ 2) 6 0 = q11EdgeS005G004082F00LogH6 := by
  have hBridge1 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge8 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082F00LogH5_exact : hsum (q11EdgeS005G004082F00LogY ^ 2) 5 1 = q11EdgeS005G004082F00LogH5 := by
  have hBridge1 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge8 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (35225018704426499291641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5696368151865289866983929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH6)) = q11EdgeS005G004082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F00LogY ^ 2) 5 0 q11EdgeS005G004082F00LogH6 q11EdgeS005G004082F00LogH5 q11EdgeS005G004082F00LogH6_exact hBridge32
theorem q11EdgeS005G004082F00LogH4_exact : hsum (q11EdgeS005G004082F00LogY ^ 2) 4 2 = q11EdgeS005G004082F00LogH4 := by
  have hBridge1 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge8 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F00LogH4 = N3.frac (62977074838858027030447988) (563940447034663696831408971) := by simp only [q11EdgeS005G004082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62660049670518188536823219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (35225018704426499291641 : Int) * (1 : Int) * (62660049670518188536823219 : Int) = (35225018704426499291641 : Int) * 5696368151865289866983929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH5) = N3.frac (35225018704426499291641) (62660049670518188536823219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62660049670518188536823219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (563940447034663696831408971 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 62660049670518188536823219 + (35225018704426499291641 : Int) * 9) * (563940447034663696831408971 : Int) = (62977074838858027030447988 : Int) * 9 * 62660049670518188536823219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH5)) = N3.frac (62977074838858027030447988) (563940447034663696831408971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563940447034663696831408971 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (563940447034663696831408971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62977074838858027030447988 : Int) * 563940447034663696831408971 = (62977074838858027030447988 : Int) * 563940447034663696831408971 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH5)) = q11EdgeS005G004082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F00LogY ^ 2) 4 1 q11EdgeS005G004082F00LogH5 q11EdgeS005G004082F00LogH4 q11EdgeS005G004082F00LogH5_exact hBridge32
theorem q11EdgeS005G004082F00LogH3_exact : hsum (q11EdgeS005G004082F00LogY ^ 2) 3 3 = q11EdgeS005G004082F00LogH3 := by
  have hBridge1 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge8 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F00LogH3 = N3.frac (3227940982510974520289534528589609873814765539105215) (22486886814258528410194875005897367114671934983989413) := by simp only [q11EdgeS005G004082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F00LogH4 = N3.frac (62977074838858027030447988) (563940447034663696831408971) := by simp only [q11EdgeS005G004082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (563940447034663696831408971 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3212412402036932630027839286556766730667419283427059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (35225018704426499291641 : Int) * (62977074838858027030447988 : Int) * (3212412402036932630027839286556766730667419283427059 : Int) = (2218368639148841465956463147549020449620893668308 : Int) * 5696368151865289866983929 * 563940447034663696831408971 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH4) = N3.frac (2218368639148841465956463147549020449620893668308) (3212412402036932630027839286556766730667419283427059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3212412402036932630027839286556766730667419283427059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22486886814258528410194875005897367114671934983989413 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3212412402036932630027839286556766730667419283427059 + (2218368639148841465956463147549020449620893668308 : Int) * 7) * (22486886814258528410194875005897367114671934983989413 : Int) = (3227940982510974520289534528589609873814765539105215 : Int) * 7 * 3212412402036932630027839286556766730667419283427059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH4)) = N3.frac (3227940982510974520289534528589609873814765539105215) (22486886814258528410194875005897367114671934983989413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22486886814258528410194875005897367114671934983989413 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22486886814258528410194875005897367114671934983989413 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3227940982510974520289534528589609873814765539105215 : Int) * 22486886814258528410194875005897367114671934983989413 = (3227940982510974520289534528589609873814765539105215 : Int) * 22486886814258528410194875005897367114671934983989413 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH4)) = q11EdgeS005G004082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F00LogY ^ 2) 3 2 q11EdgeS005G004082F00LogH4 q11EdgeS005G004082F00LogH3 q11EdgeS005G004082F00LogH4_exact hBridge32
theorem q11EdgeS005G004082F00LogH2_exact : hsum (q11EdgeS005G004082F00LogY ^ 2) 2 4 = q11EdgeS005G004082F00LogH2 := by
  have hBridge1 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge8 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F00LogH2 = N3.frac (128662107290770478860880009508038169818645576803526514811893397795462722182752) (640467929416709046081775893403504976173131452132124314592071583185251885718385) := by simp only [q11EdgeS005G004082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F00LogH3 = N3.frac (3227940982510974520289534528589609873814765539105215) (22486886814258528410194875005897367114671934983989413) := by simp only [q11EdgeS005G004082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22486886814258528410194875005897367114671934983989413 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (128093585883341809216355178680700995234626290426424862918414316637050377143677 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (35225018704426499291641 : Int) * (3227940982510974520289534528589609873814765539105215 : Int) * (128093585883341809216355178680700995234626290426424862918414316637050377143677 : Int) = (113704281485733928904966165467434916803857275420330378695816231682469007815 : Int) * 5696368151865289866983929 * 22486886814258528410194875005897367114671934983989413 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH3) = N3.frac (113704281485733928904966165467434916803857275420330378695816231682469007815) (128093585883341809216355178680700995234626290426424862918414316637050377143677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128093585883341809216355178680700995234626290426424862918414316637050377143677 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (640467929416709046081775893403504976173131452132124314592071583185251885718385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 128093585883341809216355178680700995234626290426424862918414316637050377143677 + (113704281485733928904966165467434916803857275420330378695816231682469007815 : Int) * 5) * (640467929416709046081775893403504976173131452132124314592071583185251885718385 : Int) = (128662107290770478860880009508038169818645576803526514811893397795462722182752 : Int) * 5 * 128093585883341809216355178680700995234626290426424862918414316637050377143677 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH3)) = N3.frac (128662107290770478860880009508038169818645576803526514811893397795462722182752) (640467929416709046081775893403504976173131452132124314592071583185251885718385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (640467929416709046081775893403504976173131452132124314592071583185251885718385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (640467929416709046081775893403504976173131452132124314592071583185251885718385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128662107290770478860880009508038169818645576803526514811893397795462722182752 : Int) * 640467929416709046081775893403504976173131452132124314592071583185251885718385 = (128662107290770478860880009508038169818645576803526514811893397795462722182752 : Int) * 640467929416709046081775893403504976173131452132124314592071583185251885718385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH3)) = q11EdgeS005G004082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F00LogY ^ 2) 2 3 q11EdgeS005G004082F00LogH3 q11EdgeS005G004082F00LogH2 q11EdgeS005G004082F00LogH3_exact hBridge32
theorem q11EdgeS005G004082F00LogH1_exact : hsum (q11EdgeS005G004082F00LogY ^ 2) 1 5 = q11EdgeS005G004082F00LogH1 := by
  have hBridge1 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge8 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F00LogH1 = N3.frac (1220645830276017594777491466456817469022177008903712113865291434099344115559722940154049964321819587587) (3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665) := by simp only [q11EdgeS005G004082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F00LogH2 = N3.frac (128662107290770478860880009508038169818645576803526514811893397795462722182752) (640467929416709046081775893403504976173131452132124314592071583185251885718385) := by simp only [q11EdgeS005G004082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (640467929416709046081775893403504976173131452132124314592071583185251885718385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (35225018704426499291641 : Int) * (128662107290770478860880009508038169818645576803526514811893397795462722182752 : Int) * (3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 : Int) = (4532125135868319182066086899671622058848794355174332421349619898597320783743964388208173305347976032 : Int) * 5696368151865289866983929 * 640467929416709046081775893403504976173131452132124314592071583185251885718385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH2) = N3.frac (4532125135868319182066086899671622058848794355174332421349619898597320783743964388208173305347976032) (3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 + (4532125135868319182066086899671622058848794355174332421349619898597320783743964388208173305347976032 : Int) * 3) * (3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 : Int) = (1220645830276017594777491466456817469022177008903712113865291434099344115559722940154049964321819587587 : Int) * 3 * 3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH2)) = N3.frac (1220645830276017594777491466456817469022177008903712113865291434099344115559722940154049964321819587587) (3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1220645830276017594777491466456817469022177008903712113865291434099344115559722940154049964321819587587 : Int) * 3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 = (1220645830276017594777491466456817469022177008903712113865291434099344115559722940154049964321819587587 : Int) * 3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH2)) = q11EdgeS005G004082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F00LogY ^ 2) 1 4 q11EdgeS005G004082F00LogH2 q11EdgeS005G004082F00LogH1 q11EdgeS005G004082F00LogH2_exact hBridge32
theorem q11EdgeS005G004082F00LogH0_exact : hsum (q11EdgeS005G004082F00LogY ^ 2) 0 6 = q11EdgeS005G004082F00LogH0 := by
  have hBridge1 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge8 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082F00LogH0 = N3.frac (20825291409224679506977294030713474998389543102264954813426072467442261792967274374857608065257003086282357989464141748003559052) (20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785) := by simp only [q11EdgeS005G004082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082F00LogH1 = N3.frac (1220645830276017594777491466456817469022177008903712113865291434099344115559722940154049964321819587587) (3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665) := by simp only [q11EdgeS005G004082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (35225018704426499291641 : Int) * (1220645830276017594777491466456817469022177008903712113865291434099344115559722940154049964321819587587 : Int) * (20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 : Int) = (42997272202952933840627491439824836646074880692085226701153417869099317395862973294093206114792547793266218604314054256460267 : Int) * 5696368151865289866983929 * 3648341115420447826786276138671437540889984643645613344331825442602240384327936927297525373049414834665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH1) = N3.frac (42997272202952933840627491439824836646074880692085226701153417869099317395862973294093206114792547793266218604314054256460267) (20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 + (42997272202952933840627491439824836646074880692085226701153417869099317395862973294093206114792547793266218604314054256460267 : Int) * 1) * (20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 : Int) = (20825291409224679506977294030713474998389543102264954813426072467442261792967274374857608065257003086282357989464141748003559052 : Int) * 1 * 20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH1)) = N3.frac (20825291409224679506977294030713474998389543102264954813426072467442261792967274374857608065257003086282357989464141748003559052) (20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20825291409224679506977294030713474998389543102264954813426072467442261792967274374857608065257003086282357989464141748003559052 : Int) * 20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 = (20825291409224679506977294030713474998389543102264954813426072467442261792967274374857608065257003086282357989464141748003559052 : Int) * 20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082F00LogY ^ 2) * q11EdgeS005G004082F00LogH1)) = q11EdgeS005G004082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082F00LogY ^ 2) 0 5 q11EdgeS005G004082F00LogH1 q11EdgeS005G004082F00LogH0 q11EdgeS005G004082F00LogH1_exact hBridge32
theorem q11EdgeS005G004082F00LogP0_exact : (q11EdgeS005G004082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082F00LogP0 := by
  have hBridge1 : q11EdgeS005G004082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082F00LogP1_exact : (q11EdgeS005G004082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082F00LogP1 := by
  have hBridge1 : q11EdgeS005G004082F00LogP1 = N3.frac (35225018704426499291641) (5696368151865289866983929) := by simp only [q11EdgeS005G004082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge10 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (35225018704426499291641 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 1 * 5696368151865289866983929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F00LogP0 * (q11EdgeS005G004082F00LogY ^ 2)) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35225018704426499291641 : Int) * 5696368151865289866983929 = (35225018704426499291641 : Int) * 5696368151865289866983929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F00LogP0 * (q11EdgeS005G004082F00LogY ^ 2)) = q11EdgeS005G004082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F00LogY ^ 2) 0 q11EdgeS005G004082F00LogP0 q11EdgeS005G004082F00LogP1 q11EdgeS005G004082F00LogP0_exact hBridge19
theorem q11EdgeS005G004082F00LogP2_exact : (q11EdgeS005G004082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082F00LogP2 := by
  have hBridge1 : q11EdgeS005G004082F00LogP2 = N3.frac (1240801942727196730666775853352298274772472881) (32448610121585178081089285722795623542095144277041) := by simp only [q11EdgeS005G004082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F00LogP1 = N3.frac (35225018704426499291641) (5696368151865289866983929) := by simp only [q11EdgeS005G004082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge10 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge9.trans hBridge8
  have hInt11 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32448610121585178081089285722795623542095144277041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (35225018704426499291641 : Int) * (35225018704426499291641 : Int) * (32448610121585178081089285722795623542095144277041 : Int) = (1240801942727196730666775853352298274772472881 : Int) * 5696368151865289866983929 * 5696368151865289866983929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F00LogP1 * (q11EdgeS005G004082F00LogY ^ 2)) = N3.frac (1240801942727196730666775853352298274772472881) (32448610121585178081089285722795623542095144277041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32448610121585178081089285722795623542095144277041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32448610121585178081089285722795623542095144277041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1240801942727196730666775853352298274772472881 : Int) * 32448610121585178081089285722795623542095144277041 = (1240801942727196730666775853352298274772472881 : Int) * 32448610121585178081089285722795623542095144277041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F00LogP1 * (q11EdgeS005G004082F00LogY ^ 2)) = q11EdgeS005G004082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F00LogY ^ 2) 1 q11EdgeS005G004082F00LogP1 q11EdgeS005G004082F00LogP2 q11EdgeS005G004082F00LogP1_exact hBridge19
theorem q11EdgeS005G004082F00LogP3_exact : (q11EdgeS005G004082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082F00LogP3 := by
  have hBridge1 : q11EdgeS005G004082F00LogP3 = N3.frac (43707271641054242756864755883045298793315367086967572288192382487721) (184839229268891499590700113536365072488638225723556800748072606979870674089) := by simp only [q11EdgeS005G004082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F00LogP2 = N3.frac (1240801942727196730666775853352298274772472881) (32448610121585178081089285722795623542095144277041) := by simp only [q11EdgeS005G004082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge10 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge9.trans hBridge8
  have hInt11 : (32448610121585178081089285722795623542095144277041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (184839229268891499590700113536365072488638225723556800748072606979870674089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1240801942727196730666775853352298274772472881 : Int) * (35225018704426499291641 : Int) * (184839229268891499590700113536365072488638225723556800748072606979870674089 : Int) = (43707271641054242756864755883045298793315367086967572288192382487721 : Int) * 32448610121585178081089285722795623542095144277041 * 5696368151865289866983929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F00LogP2 * (q11EdgeS005G004082F00LogY ^ 2)) = N3.frac (43707271641054242756864755883045298793315367086967572288192382487721) (184839229268891499590700113536365072488638225723556800748072606979870674089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184839229268891499590700113536365072488638225723556800748072606979870674089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (184839229268891499590700113536365072488638225723556800748072606979870674089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (43707271641054242756864755883045298793315367086967572288192382487721 : Int) * 184839229268891499590700113536365072488638225723556800748072606979870674089 = (43707271641054242756864755883045298793315367086967572288192382487721 : Int) * 184839229268891499590700113536365072488638225723556800748072606979870674089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F00LogP2 * (q11EdgeS005G004082F00LogY ^ 2)) = q11EdgeS005G004082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F00LogY ^ 2) 2 q11EdgeS005G004082F00LogP2 q11EdgeS005G004082F00LogP3 q11EdgeS005G004082F00LogP2_exact hBridge19
theorem q11EdgeS005G004082F00LogP4_exact : (q11EdgeS005G004082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082F00LogP4 := by
  have hBridge1 : q11EdgeS005G004082F00LogP4 = N3.frac (1539589461075585595783587952528925159847959643186322924621560306703945787972929139880440161) (1052912298822640065450584744205321079621929190085314096488261310996317571234613831831897654559715681) := by simp only [q11EdgeS005G004082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F00LogP3 = N3.frac (43707271641054242756864755883045298793315367086967572288192382487721) (184839229268891499590700113536365072488638225723556800748072606979870674089) := by simp only [q11EdgeS005G004082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge10 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge9.trans hBridge8
  have hInt11 : (184839229268891499590700113536365072488638225723556800748072606979870674089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1052912298822640065450584744205321079621929190085314096488261310996317571234613831831897654559715681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (43707271641054242756864755883045298793315367086967572288192382487721 : Int) * (35225018704426499291641 : Int) * (1052912298822640065450584744205321079621929190085314096488261310996317571234613831831897654559715681 : Int) = (1539589461075585595783587952528925159847959643186322924621560306703945787972929139880440161 : Int) * 184839229268891499590700113536365072488638225723556800748072606979870674089 * 5696368151865289866983929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F00LogP3 * (q11EdgeS005G004082F00LogY ^ 2)) = N3.frac (1539589461075585595783587952528925159847959643186322924621560306703945787972929139880440161) (1052912298822640065450584744205321079621929190085314096488261310996317571234613831831897654559715681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1052912298822640065450584744205321079621929190085314096488261310996317571234613831831897654559715681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1052912298822640065450584744205321079621929190085314096488261310996317571234613831831897654559715681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1539589461075585595783587952528925159847959643186322924621560306703945787972929139880440161 : Int) * 1052912298822640065450584744205321079621929190085314096488261310996317571234613831831897654559715681 = (1539589461075585595783587952528925159847959643186322924621560306703945787972929139880440161 : Int) * 1052912298822640065450584744205321079621929190085314096488261310996317571234613831831897654559715681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F00LogP3 * (q11EdgeS005G004082F00LogY ^ 2)) = q11EdgeS005G004082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F00LogY ^ 2) 3 q11EdgeS005G004082F00LogP3 q11EdgeS005G004082F00LogP4 q11EdgeS005G004082F00LogP3_exact hBridge19
theorem q11EdgeS005G004082F00LogP5_exact : (q11EdgeS005G004082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082F00LogP5 := by
  have hBridge1 : q11EdgeS005G004082F00LogP5 = N3.frac (54232067563525416383796555362621416074747576342713648659856565764841041880753842780025256850420666476097787994201) (5997776085720556009563251526485901922581087509833439996168807806514621205071114401605631993980435941843893728963875236290649) := by simp only [q11EdgeS005G004082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F00LogP4 = N3.frac (1539589461075585595783587952528925159847959643186322924621560306703945787972929139880440161) (1052912298822640065450584744205321079621929190085314096488261310996317571234613831831897654559715681) := by simp only [q11EdgeS005G004082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge10 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge9.trans hBridge8
  have hInt11 : (1052912298822640065450584744205321079621929190085314096488261310996317571234613831831897654559715681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5997776085720556009563251526485901922581087509833439996168807806514621205071114401605631993980435941843893728963875236290649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1539589461075585595783587952528925159847959643186322924621560306703945787972929139880440161 : Int) * (35225018704426499291641 : Int) * (5997776085720556009563251526485901922581087509833439996168807806514621205071114401605631993980435941843893728963875236290649 : Int) = (54232067563525416383796555362621416074747576342713648659856565764841041880753842780025256850420666476097787994201 : Int) * 1052912298822640065450584744205321079621929190085314096488261310996317571234613831831897654559715681 * 5696368151865289866983929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F00LogP4 * (q11EdgeS005G004082F00LogY ^ 2)) = N3.frac (54232067563525416383796555362621416074747576342713648659856565764841041880753842780025256850420666476097787994201) (5997776085720556009563251526485901922581087509833439996168807806514621205071114401605631993980435941843893728963875236290649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5997776085720556009563251526485901922581087509833439996168807806514621205071114401605631993980435941843893728963875236290649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5997776085720556009563251526485901922581087509833439996168807806514621205071114401605631993980435941843893728963875236290649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (54232067563525416383796555362621416074747576342713648659856565764841041880753842780025256850420666476097787994201 : Int) * 5997776085720556009563251526485901922581087509833439996168807806514621205071114401605631993980435941843893728963875236290649 = (54232067563525416383796555362621416074747576342713648659856565764841041880753842780025256850420666476097787994201 : Int) * 5997776085720556009563251526485901922581087509833439996168807806514621205071114401605631993980435941843893728963875236290649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F00LogP4 * (q11EdgeS005G004082F00LogY ^ 2)) = q11EdgeS005G004082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F00LogY ^ 2) 4 q11EdgeS005G004082F00LogP4 q11EdgeS005G004082F00LogP5 q11EdgeS005G004082F00LogP4_exact hBridge19
theorem q11EdgeS005G004082F00LogP6_exact : (q11EdgeS005G004082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082F00LogP6 := by
  have hBridge1 : q11EdgeS005G004082F00LogP6 = N3.frac (1910325594304904438698692148035499690356363512595492360177581003628863140087769085291370958485241561119483847973679690772877720715773841) (34165540676717836010300287664683846248111416642642185487246896637736913550665505173216613181457203031189316556443308079019564777616349807631255979921) := by simp only [q11EdgeS005G004082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082F00LogP5 = N3.frac (54232067563525416383796555362621416074747576342713648659856565764841041880753842780025256850420666476097787994201) (5997776085720556009563251526485901922581087509833439996168807806514621205071114401605631993980435941843893728963875236290649) := by simp only [q11EdgeS005G004082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge10 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge9.trans hBridge8
  have hInt11 : (5997776085720556009563251526485901922581087509833439996168807806514621205071114401605631993980435941843893728963875236290649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34165540676717836010300287664683846248111416642642185487246896637736913550665505173216613181457203031189316556443308079019564777616349807631255979921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54232067563525416383796555362621416074747576342713648659856565764841041880753842780025256850420666476097787994201 : Int) * (35225018704426499291641 : Int) * (34165540676717836010300287664683846248111416642642185487246896637736913550665505173216613181457203031189316556443308079019564777616349807631255979921 : Int) = (1910325594304904438698692148035499690356363512595492360177581003628863140087769085291370958485241561119483847973679690772877720715773841 : Int) * 5997776085720556009563251526485901922581087509833439996168807806514621205071114401605631993980435941843893728963875236290649 * 5696368151865289866983929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082F00LogP5 * (q11EdgeS005G004082F00LogY ^ 2)) = N3.frac (1910325594304904438698692148035499690356363512595492360177581003628863140087769085291370958485241561119483847973679690772877720715773841) (34165540676717836010300287664683846248111416642642185487246896637736913550665505173216613181457203031189316556443308079019564777616349807631255979921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34165540676717836010300287664683846248111416642642185487246896637736913550665505173216613181457203031189316556443308079019564777616349807631255979921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (34165540676717836010300287664683846248111416642642185487246896637736913550665505173216613181457203031189316556443308079019564777616349807631255979921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1910325594304904438698692148035499690356363512595492360177581003628863140087769085291370958485241561119483847973679690772877720715773841 : Int) * 34165540676717836010300287664683846248111416642642185487246896637736913550665505173216613181457203031189316556443308079019564777616349807631255979921 = (1910325594304904438698692148035499690356363512595492360177581003628863140087769085291370958485241561119483847973679690772877720715773841 : Int) * 34165540676717836010300287664683846248111416642642185487246896637736913550665505173216613181457203031189316556443308079019564777616349807631255979921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082F00LogP5 * (q11EdgeS005G004082F00LogY ^ 2)) = q11EdgeS005G004082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F00LogY ^ 2) 5 q11EdgeS005G004082F00LogP5 q11EdgeS005G004082F00LogP6 q11EdgeS005G004082F00LogP5_exact hBridge19
def q11EdgeS005G004082F00LogPositive : QI := ⟨((1697528993697 : Rat) / 1099511627776), ((1697528993699 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082F00LogPositive_exact : logPos q11EdgeS005G004082F00LogArgument q11EdgeS005G004082F00LogK = q11EdgeS005G004082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082F00LogArgument q11EdgeS005G004082F00LogK q11EdgeS005G004082F00LogDown q11EdgeS005G004082F00LogUp q11EdgeS005G004082F00LogY q11EdgeS005G004082F00LogH0 q11EdgeS005G004082F00LogP6 q11EdgeS005G004082F00LogPositive
    q11EdgeS005G004082F00LogDown_exact q11EdgeS005G004082F00LogUp_exact q11EdgeS005G004082F00LogY_exact q11EdgeS005G004082F00LogH0_exact q11EdgeS005G004082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F00LogDown = N3.frac (1287194921397) (1099511627776) := by simp only [q11EdgeS005G004082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082F00LogUp = N3.frac (643597460699) (549755813888) := by simp only [q11EdgeS005G004082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082F00LogY = N3.frac (187683293621) (2386706549173) := by simp only [q11EdgeS005G004082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082F00LogH0 = N3.frac (20825291409224679506977294030713474998389543102264954813426072467442261792967274374857608065257003086282357989464141748003559052) (20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785) := by simp only [q11EdgeS005G004082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082F00LogP6 = N3.frac (1910325594304904438698692148035499690356363512595492360177581003628863140087769085291370958485241561119483847973679690772877720715773841) (34165540676717836010300287664683846248111416642642185487246896637736913550665505173216613181457203031189316556443308079019564777616349807631255979921) := by simp only [q11EdgeS005G004082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1287194921397 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2386706549173 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2386706549173 ≤ (187683293621 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G004082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (187683293621 : Int) * (20825291409224679506977294030713474998389543102264954813426072467442261792967274374857608065257003086282357989464141748003559052 : Int) * (49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805 : Int) = (3908559282300404391867640993746447720243987120198428744386542831883789982953826869340469674577367839069234991848833740141316164109528407292 : Int) * 2386706549173 * 20782294137021726573136666539273650161743468221572869586724919049573162475571411401563514859142210538489091770859827693747098785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogH0) = N3.frac (3908559282300404391867640993746447720243987120198428744386542831883789982953826869340469674577367839069234991848833740141316164109528407292) (49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3908559282300404391867640993746447720243987120198428744386542831883789982953826869340469674577367839069234991848833740141316164109528407292 : Int) * (49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805 : Int) = (7817118564600808783735281987492895440487974240396857488773085663767579965907653738680939349154735678138469983697667480282632328219056814584 : Int) * 1 * 49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogH0)) = N3.frac (7817118564600808783735281987492895440487974240396857488773085663767579965907653738680939349154735678138469983697667480282632328219056814584) (49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34165540676717836010300287664683846248111416642642185487246896637736913550665505173216613181457203031189316556443308079019564777616349807631255979921 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (81543119689158989567963913655666801620866902383584971845262022274506485228748690549574602470750105918154289208493123303685297051537055401876037341093070487155333 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (187683293621 : Int) * (1910325594304904438698692148035499690356363512595492360177581003628863140087769085291370958485241561119483847973679690772877720715773841 : Int) * (81543119689158989567963913655666801620866902383584971845262022274506485228748690549574602470750105918154289208493123303685297051537055401876037341093070487155333 : Int) = (358536199427638705168632833568433886716607955260270724436271223205587787231516820945586967939017793310700504503211051283130493680227816086633968261 : Int) * 2386706549173 * 34165540676717836010300287664683846248111416642642185487246896637736913550665505173216613181457203031189316556443308079019564777616349807631255979921 := by decide +kernel
  have hBridge31 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogP6) = N3.frac (358536199427638705168632833568433886716607955260270724436271223205587787231516820945586967939017793310700504503211051283130493680227816086633968261) (81543119689158989567963913655666801620866902383584971845262022274506485228748690549574602470750105918154289208493123303685297051537055401876037341093070487155333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2386706549173 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (187683293621 : Int) * (187683293621 : Int) * (5696368151865289866983929 : Int) = (35225018704426499291641 : Int) * 2386706549173 * 2386706549173 := by decide +kernel
  have hBridge36 : (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) = N3.frac (35225018704426499291641) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G004082F00LogY ^ 2) = (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogY) := pow_two q11EdgeS005G004082F00LogY
  have hBridge38 : (q11EdgeS005G004082F00LogY ^ 2) = N3.frac (35225018704426499291641) (5696368151865289866983929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5696368151865289866983929 - (35225018704426499291641 : Int) * 1) * (5696368151865289866983929 : Int) = (5661143133160863367692288 : Int) * 1 * 5696368151865289866983929 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G004082F00LogY ^ 2)) = N3.frac (5661143133160863367692288) (5696368151865289866983929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81543119689158989567963913655666801620866902383584971845262022274506485228748690549574602470750105918154289208493123303685297051537055401876037341093070487155333 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5696368151865289866983929 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (81038875960577761292025650494372324060148093441955973618719667190499320594963854721419314724476775334030087527886277627495214178645643328103227246059285198667776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5661143133160863367692288 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (358536199427638705168632833568433886716607955260270724436271223205587787231516820945586967939017793310700504503211051283130493680227816086633968261 : Int) * 5696368151865289866983929 * (81038875960577761292025650494372324060148093441955973618719667190499320594963854721419314724476775334030087527886277627495214178645643328103227246059285198667776 : Int) = (358536199427638705168632833568433886716607955260270724436271223205587787231516820945586967939017793310700504503211051283130493680227816086633968261 : Int) * 81543119689158989567963913655666801620866902383584971845262022274506485228748690549574602470750105918154289208493123303685297051537055401876037341093070487155333 * (5661143133160863367692288 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogP6) / ((1 : Rat) - (q11EdgeS005G004082F00LogY ^ 2))) = N3.frac (358536199427638705168632833568433886716607955260270724436271223205587787231516820945586967939017793310700504503211051283130493680227816086633968261) (81038875960577761292025650494372324060148093441955973618719667190499320594963854721419314724476775334030087527886277627495214178645643328103227246059285198667776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (81038875960577761292025650494372324060148093441955973618719667190499320594963854721419314724476775334030087527886277627495214178645643328103227246059285198667776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (40519437980288880646012825247186162030074046720977986809359833595249660297481927360709657362238387667015043763943138813747607089322821664051613623029642599333888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (358536199427638705168632833568433886716607955260270724436271223205587787231516820945586967939017793310700504503211051283130493680227816086633968261 : Int) * (40519437980288880646012825247186162030074046720977986809359833595249660297481927360709657362238387667015043763943138813747607089322821664051613623029642599333888 : Int) = (358536199427638705168632833568433886716607955260270724436271223205587787231516820945586967939017793310700504503211051283130493680227816086633968261 : Int) * 1 * 81038875960577761292025650494372324060148093441955973618719667190499320594963854721419314724476775334030087527886277627495214178645643328103227246059285198667776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogP6) / ((1 : Rat) - (q11EdgeS005G004082F00LogY ^ 2)))) = N3.frac (358536199427638705168632833568433886716607955260270724436271223205587787231516820945586967939017793310700504503211051283130493680227816086633968261) (40519437980288880646012825247186162030074046720977986809359833595249660297481927360709657362238387667015043763943138813747607089322821664051613623029642599333888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G004082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G004082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G004082F00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G004082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((643597460699 : Int) * 1099511627776 - (1287194921397 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G004082F00LogUp - q11EdgeS005G004082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1287194921397 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1287194921397 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1287194921397 : Int) = (1 : Int) * 1099511627776 * (1287194921397 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G004082F00LogUp - q11EdgeS005G004082F00LogDown) / q11EdgeS005G004082F00LogDown) = N3.frac (1) (1287194921397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (40519437980288880646012825247186162030074046720977986809359833595249660297481927360709657362238387667015043763943138813747607089322821664051613623029642599333888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (202597189901444403230064126235930810150370233604889934046799167976248301487409636803548286811191938335075218819715694068738035446614108320258068115148212996669440 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((7817118564600808783735281987492895440487974240396857488773085663767579965907653738680939349154735678138469983697667480282632328219056814584 : Int) * 40519437980288880646012825247186162030074046720977986809359833595249660297481927360709657362238387667015043763943138813747607089322821664051613623029642599333888 - (358536199427638705168632833568433886716607955260270724436271223205587787231516820945586967939017793310700504503211051283130493680227816086633968261 : Int) * 49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805) * (202597189901444403230064126235930810150370233604889934046799167976248301487409636803548286811191938335075218819715694068738035446614108320258068115148212996669440 : Int) = (31929168169618823156117338142721771495054809696220736026148246354500217755043649421548227022943939505705374966347074514124384314916655616037612867895318163768167 : Int) * 49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805 * 40519437980288880646012825247186162030074046720977986809359833595249660297481927360709657362238387667015043763943138813747607089322821664051613623029642599333888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogP6) / ((1 : Rat) - (q11EdgeS005G004082F00LogY ^ 2))))) = N3.frac (31929168169618823156117338142721771495054809696220736026148246354500217755043649421548227022943939505705374966347074514124384314916655616037612867895318163768167) (202597189901444403230064126235930810150370233604889934046799167976248301487409636803548286811191938335075218819715694068738035446614108320258068115148212996669440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G004082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (202597189901444403230064126235930810150370233604889934046799167976248301487409636803548286811191938335075218819715694068738035446614108320258068115148212996669440 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (19321173658508720705992138503640252127682708130349152950935284421562986515751804046969250374907678445346376306506699950097850365315829116845900355830022144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((31929168169618823156117338142721771495054809696220736026148246354500217755043649421548227022943939505705374966347074514124384314916655616037612867895318163768167 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 202597189901444403230064126235930810150370233604889934046799167976248301487409636803548286811191938335075218819715694068738035446614108320258068115148212996669440) * (19321173658508720705992138503640252127682708130349152950935284421562986515751804046969250374907678445346376306506699950097850365315829116845900355830022144000000000000000000000 : Int) = (29829836855766949422862911890571882797298800136553498222540973650054284878583551950295660575536974058253688939199843640999865234624742214830641534537318474310337703593042444471 : Int) * 202597189901444403230064126235930810150370233604889934046799167976248301487409636803548286811191938335075218819715694068738035446614108320258068115148212996669440 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogP6) / ((1 : Rat) - (q11EdgeS005G004082F00LogY ^ 2))))) + ((q11EdgeS005G004082F00LogK : Rat) * L2.lo)) = N3.frac (29829836855766949422862911890571882797298800136553498222540973650054284878583551950295660575536974058253688939199843640999865234624742214830641534537318474310337703593042444471) (19321173658508720705992138503640252127682708130349152950935284421562986515751804046969250374907678445346376306506699950097850365315829116845900355830022144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (40519437980288880646012825247186162030074046720977986809359833595249660297481927360709657362238387667015043763943138813747607089322821664051613623029642599333888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (22510798877938267025562680692881201127818914844987770449644351997360922387489959644838698534576882037230579868857299340970892827401567591139785346127579221852160 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((7817118564600808783735281987492895440487974240396857488773085663767579965907653738680939349154735678138469983697667480282632328219056814584 : Int) * 40519437980288880646012825247186162030074046720977986809359833595249660297481927360709657362238387667015043763943138813747607089322821664051613623029642599333888 + (358536199427638705168632833568433886716607955260270724436271223205587787231516820945586967939017793310700504503211051283130493680227816086633968261 : Int) * 49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805) * (22510798877938267025562680692881201127818914844987770449644351997360922387489959644838698534576882037230579868857299340970892827401567591139785346127579221852160 : Int) = (3547685352180267613123512725530384202598943781676433567300094340193842274141745033268949132350377263931640571586686835463268491714387435663823905117353833716753 : Int) * 49601237523669395053097368198466229855462386340382970925691394195614533530663497217558763926244014485180334317731770994036517210927691054805 * 40519437980288880646012825247186162030074046720977986809359833595249660297481927360709657362238387667015043763943138813747607089322821664051613623029642599333888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogP6) / ((1 : Rat) - (q11EdgeS005G004082F00LogY ^ 2))))) = N3.frac (3547685352180267613123512725530384202598943781676433567300094340193842274141745033268949132350377263931640571586686835463268491714387435663823905117353833716753) (22510798877938267025562680692881201127818914844987770449644351997360922387489959644838698534576882037230579868857299340970892827401567591139785346127579221852160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (22510798877938267025562680692881201127818914844987770449644351997360922387489959644838698534576882037230579868857299340970892827401567591139785346127579221852160 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1287194921397 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (202597189901444403230064126235930810150370233604889934046799167976248301487409636803548286811191938335075218819715694068738035446614108320258068115148212996669440 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((3547685352180267613123512725530384202598943781676433567300094340193842274141745033268949132350377263931640571586686835463268491714387435663823905117353833716753 : Int) * 1287194921397 + (1 : Int) * 22510798877938267025562680692881201127818914844987770449644351997360922387489959644838698534576882037230579868857299340970892827401567591139785346127579221852160) * (202597189901444403230064126235930810150370233604889934046799167976248301487409636803548286811191938335075218819715694068738035446614108320258068115148212996669440 : Int) = (31929168169779802854069345403895548124280875625318624234446176242020880110479904473801329360662725486015296356898875752977766018231231084401176892453592526470297 : Int) * 22510798877938267025562680692881201127818914844987770449644351997360922387489959644838698534576882037230579868857299340970892827401567591139785346127579221852160 * 1287194921397 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogP6) / ((1 : Rat) - (q11EdgeS005G004082F00LogY ^ 2))))) + ((q11EdgeS005G004082F00LogUp - q11EdgeS005G004082F00LogDown) / q11EdgeS005G004082F00LogDown)) = N3.frac (31929168169779802854069345403895548124280875625318624234446176242020880110479904473801329360662725486015296356898875752977766018231231084401176892453592526470297) (202597189901444403230064126235930810150370233604889934046799167976248301487409636803548286811191938335075218819715694068738035446614108320258068115148212996669440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G004082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (202597189901444403230064126235930810150370233604889934046799167976248301487409636803548286811191938335075218819715694068738035446614108320258068115148212996669440 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (19321173658508720705992138503640252127682708130349152950935284421562986515751804046969250374907678445346376306506699950097850365315829116845900355830022144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((31929168169779802854069345403895548124280875625318624234446176242020880110479904473801329360662725486015296356898875752977766018231231084401176892453592526470297 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 202597189901444403230064126235930810150370233604889934046799167976248301487409636803548286811191938335075218819715694068738035446614108320258068115148212996669440) * (19321173658508720705992138503640252127682708130349152950935284421562986515751804046969250374907678445346376306506699950097850365315829116845900355830022144000000000000000000000 : Int) = (29829836855782301643241520750680894012097364492553420958575240155746809046934711369184286573146456370829698495414575345284870054585718515690192019714501871540738374238784520009 : Int) * 202597189901444403230064126235930810150370233604889934046799167976248301487409636803548286811191938335075218819715694068738035446614108320258068115148212996669440 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogP6) / ((1 : Rat) - (q11EdgeS005G004082F00LogY ^ 2))))) + ((q11EdgeS005G004082F00LogUp - q11EdgeS005G004082F00LogDown) / q11EdgeS005G004082F00LogDown)) + ((q11EdgeS005G004082F00LogK : Rat) * L2.hi)) = N3.frac (29829836855782301643241520750680894012097364492553420958575240155746809046934711369184286573146456370829698495414575345284870054585718515690192019714501871540738374238784520009) (19321173658508720705992138503640252127682708130349152950935284421562986515751804046969250374907678445346376306506699950097850365315829116845900355830022144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (19321173658508720705992138503640252127682708130349152950935284421562986515751804046969250374907678445346376306506699950097850365315829116845900355830022144000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1697528993697 : Int) * 19321173658508720705992138503640252127682708130349152950935284421562986515751804046969250374907678445346376306506699950097850365315829116845900355830022144000000000000000000000 ≤ (29829836855766949422862911890571882797298800136553498222540973650054284878583551950295660575536974058253688939199843640999865234624742214830641534537318474310337703593042444471 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (29829836855766949422862911890571882797298800136553498222540973650054284878583551950295660575536974058253688939199843640999865234624742214830641534537318474310337703593042444471 : Int) * 1099511627776 < ((1697528993697 : Int)+1) * 19321173658508720705992138503640252127682708130349152950935284421562986515751804046969250374907678445346376306506699950097850365315829116845900355830022144000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogP6) / ((1 : Rat) - (q11EdgeS005G004082F00LogY ^ 2))))) + ((q11EdgeS005G004082F00LogK : Rat) * L2.lo))) = N3.frac (1697528993697) 1099511627776 := root129_rdn_cert (1697528993697 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (19321173658508720705992138503640252127682708130349152950935284421562986515751804046969250374907678445346376306506699950097850365315829116845900355830022144000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1697528993699 : Int)-1) * 19321173658508720705992138503640252127682708130349152950935284421562986515751804046969250374907678445346376306506699950097850365315829116845900355830022144000000000000000000000 < (29829836855782301643241520750680894012097364492553420958575240155746809046934711369184286573146456370829698495414575345284870054585718515690192019714501871540738374238784520009 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (29829836855782301643241520750680894012097364492553420958575240155746809046934711369184286573146456370829698495414575345284870054585718515690192019714501871540738374238784520009 : Int) * 1099511627776 ≤ (1697528993699 : Int) * 19321173658508720705992138503640252127682708130349152950935284421562986515751804046969250374907678445346376306506699950097850365315829116845900355830022144000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogP6) / ((1 : Rat) - (q11EdgeS005G004082F00LogY ^ 2))))) + ((q11EdgeS005G004082F00LogUp - q11EdgeS005G004082F00LogDown) / q11EdgeS005G004082F00LogDown)) + ((q11EdgeS005G004082F00LogK : Rat) * L2.hi))) = N3.frac (1697528993699) 1099511627776 := root129_rup_cert (1697528993699 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G004082F00LogPositive.lo = N3.frac (1697528993697) (1099511627776) := by simp only [q11EdgeS005G004082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G004082F00LogPositive.hi = N3.frac (1697528993699) (1099511627776) := by simp only [q11EdgeS005G004082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1697528993697 : Int) * 1099511627776 = (1697528993697 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogP6) / ((1 : Rat) - (q11EdgeS005G004082F00LogY ^ 2))))) + ((q11EdgeS005G004082F00LogK : Rat) * L2.lo))) = q11EdgeS005G004082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1697528993699 : Int) * 1099511627776 = (1697528993699 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082F00LogY * q11EdgeS005G004082F00LogP6) / ((1 : Rat) - (q11EdgeS005G004082F00LogY ^ 2))))) + ((q11EdgeS005G004082F00LogUp - q11EdgeS005G004082F00LogDown) / q11EdgeS005G004082F00LogDown)) + ((q11EdgeS005G004082F00LogK : Rat) * L2.hi))) = q11EdgeS005G004082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G004082F00LogValue : QI := ⟨((1697528993697 : Rat) / 1099511627776), ((1697528993699 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082F00LogValue_exact : logI q11EdgeS005G004082F00LogArgument = q11EdgeS005G004082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082F00LogArgument q11EdgeS005G004082F00LogK q11EdgeS005G004082F00LogPositive q11EdgeS005G004082F00LogValue q11EdgeS005G004082F00LogK_exact q11EdgeS005G004082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F00LogArgument = N3.frac (1334071162109490293888134434027375902072281) (284888234609376841934138048887332025000000) := by simp only [q11EdgeS005G004082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (284888234609376841934138048887332025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 284888234609376841934138048887332025000000 < (1334071162109490293888134434027375902072281 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082F00LogPositive.lo = N3.frac (1697528993697) (1099511627776) := by simp only [q11EdgeS005G004082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082F00LogPositive.hi = N3.frac (1697528993699) (1099511627776) := by simp only [q11EdgeS005G004082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082F00LogValue.lo = N3.frac (1697528993697) (1099511627776) := by simp only [q11EdgeS005G004082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082F00LogValue.hi = N3.frac (1697528993699) (1099511627776) := by simp only [q11EdgeS005G004082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1697528993697 : Int) * 1099511627776 = (1697528993697 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082F00LogPositive.lo = q11EdgeS005G004082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1697528993699 : Int) * 1099511627776 = (1697528993699 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082F00LogPositive.hi = q11EdgeS005G004082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082F00AtanMagnitude : Rat := ((985642978715362647909 : Rat) / 602145398237500000000)
def q11EdgeS005G004082F00AtanReduced : Rat := ((602145398237500000000 : Rat) / 985642978715362647909)
def q11EdgeS005G004082F00AtanRatio : Rat := ((218647817759637352091 : Rat) / 2573431355668225295818)
def q11EdgeS005G004082F00AtanDown : Rat := ((93418391551 : Rat) / 1099511627776)
def q11EdgeS005G004082F00AtanUp : Rat := ((45614449 : Rat) / 536870912)
def q11EdgeS005G004082F00AtanIndex : Nat := 2
theorem q11EdgeS005G004082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082F00AtanArgument = q11EdgeS005G004082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082F00AtanArgument = N3.frac (985642978715362647909) (602145398237500000000) := by simp only [q11EdgeS005G004082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 602145398237500000000 ≤ (985642978715362647909 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082F00AtanMagnitude = N3.frac (985642978715362647909) (602145398237500000000) := by simp only [q11EdgeS005G004082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (985642978715362647909 : Int) * 602145398237500000000 = (985642978715362647909 : Int) * 602145398237500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082F00AtanArgument = q11EdgeS005G004082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082F00AtanMagnitude = q11EdgeS005G004082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G004082F00AtanMagnitude = N3.frac (985642978715362647909) (602145398237500000000) := by simp only [q11EdgeS005G004082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 602145398237500000000 < (985642978715362647909 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G004082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (602145398237500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (985642978715362647909 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (985642978715362647909 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 602145398237500000000 * (985642978715362647909 : Int) = (602145398237500000000 : Int) * 1 * (985642978715362647909 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G004082F00AtanMagnitude) = N3.frac (602145398237500000000) (985642978715362647909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G004082F00AtanReduced = N3.frac (602145398237500000000) (985642978715362647909) := by simp only [q11EdgeS005G004082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (985642978715362647909 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (985642978715362647909 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (602145398237500000000 : Int) * 985642978715362647909 = (602145398237500000000 : Int) * 985642978715362647909 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G004082F00AtanMagnitude) = q11EdgeS005G004082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G004082F00AtanIndex_exact : atIdx q11EdgeS005G004082F00AtanReduced = q11EdgeS005G004082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G004082F00AtanReduced = N3.frac (602145398237500000000) (985642978715362647909) := by simp only [q11EdgeS005G004082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (985642978715362647909 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 985642978715362647909 ≤ (602145398237500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (985642978715362647909 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 985642978715362647909 ≤ (602145398237500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (985642978715362647909 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (602145398237500000000 : Int) * 8 < (5 : Int) * 985642978715362647909 := by decide +kernel
  have hBridge37 : q11EdgeS005G004082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G004082F00AtanIndex]
theorem q11EdgeS005G004082F00AtanRatio_exact : (q11EdgeS005G004082F00AtanReduced - (q11EdgeS005G004082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082F00AtanReduced * ((q11EdgeS005G004082F00AtanIndex : Rat) / 4)) = q11EdgeS005G004082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G004082F00AtanReduced = N3.frac (602145398237500000000) (985642978715362647909) := by simp only [q11EdgeS005G004082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G004082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G004082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G004082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (985642978715362647909 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1971285957430725295818 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((602145398237500000000 : Int) * 2 - (1 : Int) * 985642978715362647909) * (1971285957430725295818 : Int) = (218647817759637352091 : Int) * 985642978715362647909 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082F00AtanReduced - ((q11EdgeS005G004082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (218647817759637352091) (1971285957430725295818) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (985642978715362647909 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (985642978715362647909 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (602145398237500000000 : Int) * (1 : Int) * (985642978715362647909 : Int) = (301072699118750000000 : Int) * 985642978715362647909 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082F00AtanReduced * ((q11EdgeS005G004082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (301072699118750000000) (985642978715362647909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (985642978715362647909 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (985642978715362647909 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 985642978715362647909 + (301072699118750000000 : Int) * 1) * (985642978715362647909 : Int) = (1286715677834112647909 : Int) * 1 * 985642978715362647909 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082F00AtanReduced * ((q11EdgeS005G004082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1286715677834112647909) (985642978715362647909) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971285957430725295818 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (985642978715362647909 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2573431355668225295818 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1286715677834112647909 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (218647817759637352091 : Int) * 985642978715362647909 * (2573431355668225295818 : Int) = (218647817759637352091 : Int) * 1971285957430725295818 * (1286715677834112647909 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082F00AtanReduced - ((q11EdgeS005G004082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082F00AtanReduced * ((q11EdgeS005G004082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (218647817759637352091) (2573431355668225295818) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082F00AtanRatio = N3.frac (218647817759637352091) (2573431355668225295818) := by simp only [q11EdgeS005G004082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2573431355668225295818 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2573431355668225295818 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (218647817759637352091 : Int) * 2573431355668225295818 = (218647817759637352091 : Int) * 2573431355668225295818 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082F00AtanReduced - ((q11EdgeS005G004082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082F00AtanReduced * ((q11EdgeS005G004082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082F00AtanDown_exact : rdn q11EdgeS005G004082F00AtanRatio = q11EdgeS005G004082F00AtanDown := by
  have hBridge1 : q11EdgeS005G004082F00AtanRatio = N3.frac (218647817759637352091) (2573431355668225295818) := by simp only [q11EdgeS005G004082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2573431355668225295818 : Nat) := by decide +kernel
  have hInt3 : (93418391551 : Int) * 2573431355668225295818 ≤ (218647817759637352091 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (218647817759637352091 : Int) * 1099511627776 < ((93418391551 : Int)+1) * 2573431355668225295818 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082F00AtanRatio) = N3.frac (93418391551) 1099511627776 := root129_rdn_cert (93418391551 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (93418391551 : Int) * 1099511627776 = (93418391551 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082F00AtanRatio) = q11EdgeS005G004082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082F00AtanUp_exact : rup q11EdgeS005G004082F00AtanRatio = q11EdgeS005G004082F00AtanUp := by
  have hBridge1 : q11EdgeS005G004082F00AtanRatio = N3.frac (218647817759637352091) (2573431355668225295818) := by simp only [q11EdgeS005G004082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2573431355668225295818 : Nat) := by decide +kernel
  have hInt3 : ((93418391552 : Int)-1) * 2573431355668225295818 < (218647817759637352091 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (218647817759637352091 : Int) * 1099511627776 ≤ (93418391552 : Int) * 2573431355668225295818 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082F00AtanRatio) = N3.frac (93418391552) 1099511627776 := root129_rup_cert (93418391552 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082F00AtanUp = N3.frac (45614449) (536870912) := by simp only [q11EdgeS005G004082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (536870912 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (93418391552 : Int) * 536870912 = (45614449 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082F00AtanRatio) = q11EdgeS005G004082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082F00AtanH0 : Rat := ((8926058535863960195650540326507300653079069334899682224549440158169107794201144536110859177194741090538853465159386989293253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G004082F00AtanH1 : Rat := ((2456434264666703292661198331438398799200295039923561574400650919336832409824270650870025755396227387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G004082F00AtanH2 : Rat := ((1218146767588155564136293747618136659849796900516160206832960926117255057093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G004082F00AtanH3 : Rat := ((143881087824739050318672881236658331695395125993535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G004082F00AtanH4 : Rat := ((13219641052841137388097527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G004082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082F00AtanP1 : Rat := ((8726995879975948185601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G004082F00AtanP2 : Rat := ((76160457089117174229667383137535883943731201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G004082F00AtanP3 : Rat := ((664651995233810575161098976334321826830372307583634852994002636801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G004082F00AtanP4 : Rat := ((5800415224023258439702052458178545893239070585196015384304995750417463978999545740902401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G004082F00AtanP5 : Rat := ((50620199762200742917049698812017118216104816756606925456595919698253064009379917632335635901242384508374528001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G004082F00AtanP6 : Rat := ((441762274768285355520511147083293491952934198964919006213819895103385259416311731752045776713351532250390008435964018871340719513601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G004082F00AtanH6_exact : hsum (-q11EdgeS005G004082F00AtanDown ^ 2) 6 0 = q11EdgeS005G004082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge8 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (-8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082F00AtanH5_exact : hsum (-q11EdgeS005G004082F00AtanDown ^ 2) 5 1 = q11EdgeS005G004082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge8 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (-8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8726995879975948185601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH6)) = q11EdgeS005G004082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F00AtanDown ^ 2) 5 0 q11EdgeS005G004082F00AtanH6 q11EdgeS005G004082F00AtanH5 q11EdgeS005G004082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e46a300e72ee993a : q11EdgeS005G004082F00AtanH4 = N3.frac (13219641052841137388097527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanH4_exact : hsum (-q11EdgeS005G004082F00AtanDown ^ 2) 4 2 = q11EdgeS005G004082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge8 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (-8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F00AtanH4 = N3.frac (13219641052841137388097527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e46a300e72ee993a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8726995879975948185601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8726995879975948185601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH5) = N3.frac (-8726995879975948185601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8726995879975948185601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13219641052841137388097527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH5)) = N3.frac (13219641052841137388097527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13219641052841137388097527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13219641052841137388097527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH5)) = q11EdgeS005G004082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F00AtanDown ^ 2) 4 1 q11EdgeS005G004082F00AtanH5 q11EdgeS005G004082F00AtanH4 q11EdgeS005G004082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d9c272e84567abcd : q11EdgeS005G004082F00AtanH3 = N3.frac (143881087824739050318672881236658331695395125993535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanH3_exact : hsum (-q11EdgeS005G004082F00AtanDown ^ 2) 3 3 = q11EdgeS005G004082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge8 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (-8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F00AtanH3 = N3.frac (143881087824739050318672881236658331695395125993535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9c272e84567abcd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F00AtanH4 = N3.frac (13219641052841137388097527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e46a300e72ee993a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8726995879975948185601 : Int) * (13219641052841137388097527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-115367753002905511927416743179098178648885108727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH4) = N3.frac (-115367753002905511927416743179098178648885108727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-115367753002905511927416743179098178648885108727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143881087824739050318672881236658331695395125993535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH4)) = N3.frac (143881087824739050318672881236658331695395125993535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143881087824739050318672881236658331695395125993535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143881087824739050318672881236658331695395125993535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH4)) = q11EdgeS005G004082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F00AtanDown ^ 2) 3 2 q11EdgeS005G004082F00AtanH4 q11EdgeS005G004082F00AtanH3 q11EdgeS005G004082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1570196aeaa2fc6f : q11EdgeS005G004082F00AtanH2 = N3.frac (1218146767588155564136293747618136659849796900516160206832960926117255057093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanH2_exact : hsum (-q11EdgeS005G004082F00AtanDown ^ 2) 2 4 = q11EdgeS005G004082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge8 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (-8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F00AtanH2 = N3.frac (1218146767588155564136293747618136659849796900516160206832960926117255057093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1570196aeaa2fc6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F00AtanH3 = N3.frac (143881087824739050318672881236658331695395125993535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9c272e84567abcd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8726995879975948185601 : Int) * (143881087824739050318672881236658331695395125993535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1255649660652955252986284079341174323729888003728746229062434275706089535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH3) = N3.frac (-1255649660652955252986284079341174323729888003728746229062434275706089535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1255649660652955252986284079341174323729888003728746229062434275706089535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218146767588155564136293747618136659849796900516160206832960926117255057093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH3)) = N3.frac (1218146767588155564136293747618136659849796900516160206832960926117255057093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218146767588155564136293747618136659849796900516160206832960926117255057093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218146767588155564136293747618136659849796900516160206832960926117255057093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH3)) = q11EdgeS005G004082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F00AtanDown ^ 2) 2 3 q11EdgeS005G004082F00AtanH3 q11EdgeS005G004082F00AtanH2 q11EdgeS005G004082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_17e3d6b9cd6d5e84 : q11EdgeS005G004082F00AtanH1 = N3.frac (2456434264666703292661198331438398799200295039923561574400650919336832409824270650870025755396227387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanH1_exact : hsum (-q11EdgeS005G004082F00AtanDown ^ 2) 1 5 = q11EdgeS005G004082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge8 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (-8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F00AtanH1 = N3.frac (2456434264666703292661198331438398799200295039923561574400650919336832409824270650870025755396227387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17e3d6b9cd6d5e84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F00AtanH2 = N3.frac (1218146767588155564136293747618136659849796900516160206832960926117255057093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1570196aeaa2fc6f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8726995879975948185601 : Int) * (1218146767588155564136293747618136659849796900516160206832960926117255057093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10630761821947852505051739187433893165828683398372374888182137697831373452369184406495455015517893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH2) = N3.frac (-10630761821947852505051739187433893165828683398372374888182137697831373452369184406495455015517893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10630761821947852505051739187433893165828683398372374888182137697831373452369184406495455015517893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456434264666703292661198331438398799200295039923561574400650919336832409824270650870025755396227387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH2)) = N3.frac (2456434264666703292661198331438398799200295039923561574400650919336832409824270650870025755396227387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456434264666703292661198331438398799200295039923561574400650919336832409824270650870025755396227387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456434264666703292661198331438398799200295039923561574400650919336832409824270650870025755396227387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH2)) = q11EdgeS005G004082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F00AtanDown ^ 2) 1 4 q11EdgeS005G004082F00AtanH2 q11EdgeS005G004082F00AtanH1 q11EdgeS005G004082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9acc1fc8e7f83c4c : q11EdgeS005G004082F00AtanH0 = N3.frac (8926058535863960195650540326507300653079069334899682224549440158169107794201144536110859177194741090538853465159386989293253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanH0_exact : hsum (-q11EdgeS005G004082F00AtanDown ^ 2) 0 6 = q11EdgeS005G004082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge8 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (-8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082F00AtanH0 = N3.frac (8926058535863960195650540326507300653079069334899682224549440158169107794201144536110859177194741090538853465159386989293253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9acc1fc8e7f83c4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082F00AtanH1 = N3.frac (2456434264666703292661198331438398799200295039923561574400650919336832409824270650870025755396227387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17e3d6b9cd6d5e84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8726995879975948185601 : Int) * (2456434264666703292661198331438398799200295039923561574400650919336832409824270650870025755396227387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21437291707178067507219604483135491473361237253577247408794512244236216087210203280861971920936495386551025726183075254587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH1) = N3.frac (-21437291707178067507219604483135491473361237253577247408794512244236216087210203280861971920936495386551025726183075254587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21437291707178067507219604483135491473361237253577247408794512244236216087210203280861971920936495386551025726183075254587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926058535863960195650540326507300653079069334899682224549440158169107794201144536110859177194741090538853465159386989293253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH1)) = N3.frac (8926058535863960195650540326507300653079069334899682224549440158169107794201144536110859177194741090538853465159386989293253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926058535863960195650540326507300653079069334899682224549440158169107794201144536110859177194741090538853465159386989293253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926058535863960195650540326507300653079069334899682224549440158169107794201144536110859177194741090538853465159386989293253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082F00AtanDown ^ 2)) * q11EdgeS005G004082F00AtanH1)) = q11EdgeS005G004082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082F00AtanDown ^ 2) 0 5 q11EdgeS005G004082F00AtanH1 q11EdgeS005G004082F00AtanH0 q11EdgeS005G004082F00AtanH1_exact hBridge33
theorem q11EdgeS005G004082F00AtanP0_exact : (q11EdgeS005G004082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G004082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f20f36854371944e : q11EdgeS005G004082F00AtanP1 = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanP1_exact : (q11EdgeS005G004082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G004082F00AtanP1 = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f20f36854371944e
  have hBridge2 : q11EdgeS005G004082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge10 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8726995879975948185601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F00AtanP0 * (q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8726995879975948185601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8726995879975948185601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F00AtanP0 * (q11EdgeS005G004082F00AtanDown ^ 2)) = q11EdgeS005G004082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F00AtanDown ^ 2) 0 q11EdgeS005G004082F00AtanP0 q11EdgeS005G004082F00AtanP1 q11EdgeS005G004082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_02b22a6b9c7bbd97 : q11EdgeS005G004082F00AtanP2 = N3.frac (76160457089117174229667383137535883943731201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanP2_exact : (q11EdgeS005G004082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G004082F00AtanP2 = N3.frac (76160457089117174229667383137535883943731201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02b22a6b9c7bbd97
  have hBridge2 : q11EdgeS005G004082F00AtanP1 = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f20f36854371944e
  have hBridge3 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge10 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8726995879975948185601 : Int) * (8726995879975948185601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (76160457089117174229667383137535883943731201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F00AtanP1 * (q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (76160457089117174229667383137535883943731201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76160457089117174229667383137535883943731201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (76160457089117174229667383137535883943731201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F00AtanP1 * (q11EdgeS005G004082F00AtanDown ^ 2)) = q11EdgeS005G004082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F00AtanDown ^ 2) 1 q11EdgeS005G004082F00AtanP1 q11EdgeS005G004082F00AtanP2 q11EdgeS005G004082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5ce686475e2f0870 : q11EdgeS005G004082F00AtanP3 = N3.frac (664651995233810575161098976334321826830372307583634852994002636801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanP3_exact : (q11EdgeS005G004082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G004082F00AtanP3 = N3.frac (664651995233810575161098976334321826830372307583634852994002636801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ce686475e2f0870
  have hBridge2 : q11EdgeS005G004082F00AtanP2 = N3.frac (76160457089117174229667383137535883943731201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02b22a6b9c7bbd97
  have hBridge3 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge10 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76160457089117174229667383137535883943731201 : Int) * (8726995879975948185601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (664651995233810575161098976334321826830372307583634852994002636801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F00AtanP2 * (q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (664651995233810575161098976334321826830372307583634852994002636801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (664651995233810575161098976334321826830372307583634852994002636801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (664651995233810575161098976334321826830372307583634852994002636801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F00AtanP2 * (q11EdgeS005G004082F00AtanDown ^ 2)) = q11EdgeS005G004082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F00AtanDown ^ 2) 2 q11EdgeS005G004082F00AtanP2 q11EdgeS005G004082F00AtanP3 q11EdgeS005G004082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_57dc51a2eb6a98dc : q11EdgeS005G004082F00AtanP4 = N3.frac (5800415224023258439702052458178545893239070585196015384304995750417463978999545740902401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanP4_exact : (q11EdgeS005G004082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G004082F00AtanP4 = N3.frac (5800415224023258439702052458178545893239070585196015384304995750417463978999545740902401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57dc51a2eb6a98dc
  have hBridge2 : q11EdgeS005G004082F00AtanP3 = N3.frac (664651995233810575161098976334321826830372307583634852994002636801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5ce686475e2f0870
  have hBridge3 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge10 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (664651995233810575161098976334321826830372307583634852994002636801 : Int) * (8726995879975948185601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5800415224023258439702052458178545893239070585196015384304995750417463978999545740902401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F00AtanP3 * (q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (5800415224023258439702052458178545893239070585196015384304995750417463978999545740902401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5800415224023258439702052458178545893239070585196015384304995750417463978999545740902401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5800415224023258439702052458178545893239070585196015384304995750417463978999545740902401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F00AtanP3 * (q11EdgeS005G004082F00AtanDown ^ 2)) = q11EdgeS005G004082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F00AtanDown ^ 2) 3 q11EdgeS005G004082F00AtanP3 q11EdgeS005G004082F00AtanP4 q11EdgeS005G004082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_93924a540a7875f7 : q11EdgeS005G004082F00AtanP5 = N3.frac (50620199762200742917049698812017118216104816756606925456595919698253064009379917632335635901242384508374528001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanP5_exact : (q11EdgeS005G004082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G004082F00AtanP5 = N3.frac (50620199762200742917049698812017118216104816756606925456595919698253064009379917632335635901242384508374528001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93924a540a7875f7
  have hBridge2 : q11EdgeS005G004082F00AtanP4 = N3.frac (5800415224023258439702052458178545893239070585196015384304995750417463978999545740902401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57dc51a2eb6a98dc
  have hBridge3 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge10 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5800415224023258439702052458178545893239070585196015384304995750417463978999545740902401 : Int) * (8726995879975948185601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (50620199762200742917049698812017118216104816756606925456595919698253064009379917632335635901242384508374528001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F00AtanP4 * (q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (50620199762200742917049698812017118216104816756606925456595919698253064009379917632335635901242384508374528001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50620199762200742917049698812017118216104816756606925456595919698253064009379917632335635901242384508374528001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (50620199762200742917049698812017118216104816756606925456595919698253064009379917632335635901242384508374528001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F00AtanP4 * (q11EdgeS005G004082F00AtanDown ^ 2)) = q11EdgeS005G004082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F00AtanDown ^ 2) 4 q11EdgeS005G004082F00AtanP4 q11EdgeS005G004082F00AtanP5 q11EdgeS005G004082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa7017e4719803a9 : q11EdgeS005G004082F00AtanP6 = N3.frac (441762274768285355520511147083293491952934198964919006213819895103385259416311731752045776713351532250390008435964018871340719513601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanP6_exact : (q11EdgeS005G004082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G004082F00AtanP6 = N3.frac (441762274768285355520511147083293491952934198964919006213819895103385259416311731752045776713351532250390008435964018871340719513601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa7017e4719803a9
  have hBridge2 : q11EdgeS005G004082F00AtanP5 = N3.frac (50620199762200742917049698812017118216104816756606925456595919698253064009379917632335635901242384508374528001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93924a540a7875f7
  have hBridge3 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (93418391551 : Int) * (93418391551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8726995879975948185601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082F00AtanDown ^ 2) = (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanDown) := pow_two q11EdgeS005G004082F00AtanDown
  have hBridge10 : (q11EdgeS005G004082F00AtanDown ^ 2) = N3.frac (8726995879975948185601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50620199762200742917049698812017118216104816756606925456595919698253064009379917632335635901242384508374528001 : Int) * (8726995879975948185601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (441762274768285355520511147083293491952934198964919006213819895103385259416311731752045776713351532250390008435964018871340719513601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082F00AtanP5 * (q11EdgeS005G004082F00AtanDown ^ 2)) = N3.frac (441762274768285355520511147083293491952934198964919006213819895103385259416311731752045776713351532250390008435964018871340719513601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441762274768285355520511147083293491952934198964919006213819895103385259416311731752045776713351532250390008435964018871340719513601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (441762274768285355520511147083293491952934198964919006213819895103385259416311731752045776713351532250390008435964018871340719513601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082F00AtanP5 * (q11EdgeS005G004082F00AtanDown ^ 2)) = q11EdgeS005G004082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082F00AtanDown ^ 2) 5 q11EdgeS005G004082F00AtanP5 q11EdgeS005G004082F00AtanP6 q11EdgeS005G004082F00AtanP5_exact hBridge19
def q11EdgeS005G004082F00AtanSeries : QI := ⟨((13104942551275359840125873704153751270078364552996565980046583044742931056924451642700239540540168696067540419853316767274347168244442442545809262555134070547849 : Rat) / (45045 * 2 ^ 520)), ((13104942551416264995812473949631267993738164447971892014656336016597845689263664473892478883101664380796922402368123031460915996095955634901047815263057648622199 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G004082F00AtanShifted : QI := ⟨((8086263140737452442107184210107835839863852579856962527771726080557899227828223654707724873155299160137892138856084319820791464009745307331665526632848982272271667565950694713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1617252628150178040984936533999598486274266635579749681635920682809318344795501215058132532212190229693809818381370136104681153977959723926286024956289477167814522923441501531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G004082F00AtanPositive : QI := ⟨((3015021967541921345009657191573481205111619927206635629941635782525205086041439115463588657327787240603525546818200482777364689113986695155134729439433511660882461022987700901 : Rat) / (859165191650390625 * 2 ^ 520)), ((15075109837723044487939509357723903472332952299021763632021855566596722853077615427738826247974112474011143137796178950968868596793249759774743341006320665636256843928827038407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G004082F00AtanValue : QI := ⟨((562064159161 : Rat) / 549755813888), ((281032079581 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_68bcd2d6cf9fde6b : q11EdgeS005G004082F00AtanSeries.lo = N3.frac (13104942551275359840125873704153751270078364552996565980046583044742931056924451642700239540540168696067540419853316767274347168244442442545809262555134070547849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_455af0fc6722f793 : q11EdgeS005G004082F00AtanSeries.hi = N3.frac (13104942551416264995812473949631267993738164447971892014656336016597845689263664473892478883101664380796922402368123031460915996095955634901047815263057648622199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanSeries_exact : atser q11EdgeS005G004082F00AtanRatio = q11EdgeS005G004082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082F00AtanRatio q11EdgeS005G004082F00AtanDown q11EdgeS005G004082F00AtanUp q11EdgeS005G004082F00AtanH0 q11EdgeS005G004082F00AtanP6 q11EdgeS005G004082F00AtanSeries
    q11EdgeS005G004082F00AtanDown_exact q11EdgeS005G004082F00AtanUp_exact q11EdgeS005G004082F00AtanH0_exact q11EdgeS005G004082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F00AtanDown = N3.frac (93418391551) (1099511627776) := by simp only [q11EdgeS005G004082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082F00AtanUp = N3.frac (45614449) (536870912) := by simp only [q11EdgeS005G004082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082F00AtanH0 = N3.frac (8926058535863960195650540326507300653079069334899682224549440158169107794201144536110859177194741090538853465159386989293253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9acc1fc8e7f83c4c
  have hBridge7 : q11EdgeS005G004082F00AtanP6 = N3.frac (441762274768285355520511147083293491952934198964919006213819895103385259416311731752045776713351532250390008435964018871340719513601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa7017e4719803a9
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (93418391551 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G004082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (93418391551 : Int) * (8926058535863960195650540326507300653079069334899682224549440158169107794201144536110859177194741090538853465159386989293253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (833858031310485209626760743386374396669418512890335663358434305253685083191008447526748501358200012974027354586872750388932153516505403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanH0) = N3.frac (833858031310485209626760743386374396669418512890335663358434305253685083191008447526748501358200012974027354586872750388932153516505403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (93418391551 : Int) * (441762274768285355520511147083293491952934198964919006213819895103385259416311731752045776713351532250390008435964018871340719513601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (41268721156764129138914349749887263041909274662243342635484428988161791789754719073087491614283791329272737980529079825070460427851644487985151 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanP6) = N3.frac (41268721156764129138914349749887263041909274662243342635484428988161791789754719073087491614283791329272737980529079825070460427851644487985151) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (41268721156764129138914349749887263041909274662243342635484428988161791789754719073087491614283791329272737980529079825070460427851644487985151 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (41268721156764129138914349749887263041909274662243342635484428988161791789754719073087491614283791329272737980529079825070460427851644487985151 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanP6) / (13 : Rat)) = N3.frac (41268721156764129138914349749887263041909274662243342635484428988161791789754719073087491614283791329272737980529079825070460427851644487985151) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((833858031310485209626760743386374396669418512890335663358434305253685083191008447526748501358200012974027354586872750388932153516505403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (41268721156764129138914349749887263041909274662243342635484428988161791789754719073087491614283791329272737980529079825070460427851644487985151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13104942551275359840125873704153751270078364552996565980046583044742931056924451642700239540540168696067540419853316767274347168244442442545809262555134070547849 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanH0) - ((q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanP6) / (13 : Rat))) = N3.frac (13104942551275359840125873704153751270078364552996565980046583044742931056924451642700239540540168696067540419853316767274347168244442442545809262555134070547849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((833858031310485209626760743386374396669418512890335663358434305253685083191008447526748501358200012974027354586872750388932153516505403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (41268721156764129138914349749887263041909274662243342635484428988161791789754719073087491614283791329272737980529079825070460427851644487985151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13104942551275645832363490079568683946522131271729446411319992391107394964017339603917342540743345192384427406527228627348552234767630180836574274451435807644279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanH0) + ((q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanP6) / (13 : Rat))) = N3.frac (13104942551275645832363490079568683946522131271729446411319992391107394964017339603917342540743345192384427406527228627348552234767630180836574274451435807644279) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (536870912 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((45614449 : Int) * 1099511627776 - (93418391551 : Int) * 536870912) * (1099511627776 : Int) = (1 : Int) * 536870912 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G004082F00AtanUp - q11EdgeS005G004082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13104942551275645832363490079568683946522131271729446411319992391107394964017339603917342540743345192384427406527228627348552234767630180836574274451435807644279 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13104942551416264995812473949631267993738164447971892014656336016597845689263664473892478883101664380796922402368123031460915996095955634901047815263057648622199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanH0) + ((q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G004082F00AtanUp - q11EdgeS005G004082F00AtanDown)) = N3.frac (13104942551416264995812473949631267993738164447971892014656336016597845689263664473892478883101664380796922402368123031460915996095955634901047815263057648622199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G004082F00AtanSeries.lo = N3.frac (13104942551275359840125873704153751270078364552996565980046583044742931056924451642700239540540168696067540419853316767274347168244442442545809262555134070547849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68bcd2d6cf9fde6b
  have hBridge52 : q11EdgeS005G004082F00AtanSeries.hi = N3.frac (13104942551416264995812473949631267993738164447971892014656336016597845689263664473892478883101664380796922402368123031460915996095955634901047815263057648622199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_455af0fc6722f793
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13104942551275359840125873704153751270078364552996565980046583044742931056924451642700239540540168696067540419853316767274347168244442442545809262555134070547849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13104942551275359840125873704153751270078364552996565980046583044742931056924451642700239540540168696067540419853316767274347168244442442545809262555134070547849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanH0) - ((q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanP6) / (13 : Rat))) = q11EdgeS005G004082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13104942551416264995812473949631267993738164447971892014656336016597845689263664473892478883101664380796922402368123031460915996095955634901047815263057648622199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13104942551416264995812473949631267993738164447971892014656336016597845689263664473892478883101664380796922402368123031460915996095955634901047815263057648622199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanH0) + ((q11EdgeS005G004082F00AtanDown * q11EdgeS005G004082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G004082F00AtanUp - q11EdgeS005G004082F00AtanDown)) = q11EdgeS005G004082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e0665fdc8e132fcb : q11EdgeS005G004082F00AtanShifted.lo = N3.frac (8086263140737452442107184210107835839863852579856962527771726080557899227828223654707724873155299160137892138856084319820791464009745307331665526632848982272271667565950694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58ba40004b0a87ef : q11EdgeS005G004082F00AtanShifted.hi = N3.frac (1617252628150178040984936533999598486274266635579749681635920682809318344795501215058132532212190229693809818381370136104681153977959723926286024956289477167814522923441501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanShifted_exact : atanS q11EdgeS005G004082F00AtanReduced = q11EdgeS005G004082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082F00AtanReduced q11EdgeS005G004082F00AtanRatio q11EdgeS005G004082F00AtanIndex q11EdgeS005G004082F00AtanSeries q11EdgeS005G004082F00AtanShifted
    q11EdgeS005G004082F00AtanIndex_exact q11EdgeS005G004082F00AtanRatio_exact q11EdgeS005G004082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082F00AtanSeries.lo = N3.frac (13104942551275359840125873704153751270078364552996565980046583044742931056924451642700239540540168696067540419853316767274347168244442442545809262555134070547849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68bcd2d6cf9fde6b
  have hBridge9 : q11EdgeS005G004082F00AtanSeries.hi = N3.frac (13104942551416264995812473949631267993738164447971892014656336016597845689263664473892478883101664380796922402368123031460915996095955634901047815263057648622199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_455af0fc6722f793
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13104942551275359840125873704153751270078364552996565980046583044742931056924451642700239540540168696067540419853316767274347168244442442545809262555134070547849 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8086263140737452442107184210107835839863852579856962527771726080557899227828223654707724873155299160137892138856084319820791464009745307331665526632848982272271667565950694713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G004082F00AtanSeries.lo) = N3.frac (8086263140737452442107184210107835839863852579856962527771726080557899227828223654707724873155299160137892138856084319820791464009745307331665526632848982272271667565950694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13104942551416264995812473949631267993738164447971892014656336016597845689263664473892478883101664380796922402368123031460915996095955634901047815263057648622199 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1617252628150178040984936533999598486274266635579749681635920682809318344795501215058132532212190229693809818381370136104681153977959723926286024956289477167814522923441501531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G004082F00AtanSeries.hi) = N3.frac (1617252628150178040984936533999598486274266635579749681635920682809318344795501215058132532212190229693809818381370136104681153977959723926286024956289477167814522923441501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082F00AtanShifted.lo = N3.frac (8086263140737452442107184210107835839863852579856962527771726080557899227828223654707724873155299160137892138856084319820791464009745307331665526632848982272271667565950694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0665fdc8e132fcb
  have hBridge21 : q11EdgeS005G004082F00AtanShifted.hi = N3.frac (1617252628150178040984936533999598486274266635579749681635920682809318344795501215058132532212190229693809818381370136104681153977959723926286024956289477167814522923441501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58ba40004b0a87ef
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8086263140737452442107184210107835839863852579856962527771726080557899227828223654707724873155299160137892138856084319820791464009745307331665526632848982272271667565950694713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8086263140737452442107184210107835839863852579856962527771726080557899227828223654707724873155299160137892138856084319820791464009745307331665526632848982272271667565950694713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G004082F00AtanSeries.lo) = q11EdgeS005G004082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1617252628150178040984936533999598486274266635579749681635920682809318344795501215058132532212190229693809818381370136104681153977959723926286024956289477167814522923441501531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1617252628150178040984936533999598486274266635579749681635920682809318344795501215058132532212190229693809818381370136104681153977959723926286024956289477167814522923441501531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G004082F00AtanSeries.hi) = q11EdgeS005G004082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_02f6a27d2f882715 : q11EdgeS005G004082F00AtanPositive.lo = N3.frac (3015021967541921345009657191573481205111619927206635629941635782525205086041439115463588657327787240603525546818200482777364689113986695155134729439433511660882461022987700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b06867329721a69 : q11EdgeS005G004082F00AtanPositive.hi = N3.frac (15075109837723044487939509357723903472332952299021763632021855566596722853077615427738826247974112474011143137796178950968868596793249759774743341006320665636256843928827038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082F00AtanPositive_exact : atanP q11EdgeS005G004082F00AtanMagnitude = q11EdgeS005G004082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082F00AtanMagnitude q11EdgeS005G004082F00AtanReduced q11EdgeS005G004082F00AtanShifted q11EdgeS005G004082F00AtanPositive
    q11EdgeS005G004082F00AtanReduced_exact q11EdgeS005G004082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F00AtanMagnitude = N3.frac (985642978715362647909) (602145398237500000000) := by simp only [q11EdgeS005G004082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 602145398237500000000 < (985642978715362647909 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G004082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G004082F00AtanShifted.lo = N3.frac (8086263140737452442107184210107835839863852579856962527771726080557899227828223654707724873155299160137892138856084319820791464009745307331665526632848982272271667565950694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0665fdc8e132fcb
  have hBridge24 : q11EdgeS005G004082F00AtanShifted.hi = N3.frac (1617252628150178040984936533999598486274266635579749681635920682809318344795501215058132532212190229693809818381370136104681153977959723926286024956289477167814522923441501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58ba40004b0a87ef
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1617252628150178040984936533999598486274266635579749681635920682809318344795501215058132532212190229693809818381370136104681153977959723926286024956289477167814522923441501531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3015021967541921345009657191573481205111619927206635629941635782525205086041439115463588657327787240603525546818200482777364689113986695155134729439433511660882461022987700901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G004082F00AtanShifted.hi) = N3.frac (3015021967541921345009657191573481205111619927206635629941635782525205086041439115463588657327787240603525546818200482777364689113986695155134729439433511660882461022987700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8086263140737452442107184210107835839863852579856962527771726080557899227828223654707724873155299160137892138856084319820791464009745307331665526632848982272271667565950694713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15075109837723044487939509357723903472332952299021763632021855566596722853077615427738826247974112474011143137796178950968868596793249759774743341006320665636256843928827038407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G004082F00AtanShifted.lo) = N3.frac (15075109837723044487939509357723903472332952299021763632021855566596722853077615427738826247974112474011143137796178950968868596793249759774743341006320665636256843928827038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G004082F00AtanPositive.lo = N3.frac (3015021967541921345009657191573481205111619927206635629941635782525205086041439115463588657327787240603525546818200482777364689113986695155134729439433511660882461022987700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02f6a27d2f882715
  have hBridge46 : q11EdgeS005G004082F00AtanPositive.hi = N3.frac (15075109837723044487939509357723903472332952299021763632021855566596722853077615427738826247974112474011143137796178950968868596793249759774743341006320665636256843928827038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b06867329721a69
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3015021967541921345009657191573481205111619927206635629941635782525205086041439115463588657327787240603525546818200482777364689113986695155134729439433511660882461022987700901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3015021967541921345009657191573481205111619927206635629941635782525205086041439115463588657327787240603525546818200482777364689113986695155134729439433511660882461022987700901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G004082F00AtanShifted.hi) = q11EdgeS005G004082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15075109837723044487939509357723903472332952299021763632021855566596722853077615427738826247974112474011143137796178950968868596793249759774743341006320665636256843928827038407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15075109837723044487939509357723903472332952299021763632021855566596722853077615427738826247974112474011143137796178950968868596793249759774743341006320665636256843928827038407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G004082F00AtanShifted.lo) = q11EdgeS005G004082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G004082F00AtanValue_exact : atanI q11EdgeS005G004082F00AtanArgument = q11EdgeS005G004082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082F00AtanArgument q11EdgeS005G004082F00AtanMagnitude q11EdgeS005G004082F00AtanPositive q11EdgeS005G004082F00AtanValue
    q11EdgeS005G004082F00AtanMagnitude_exact q11EdgeS005G004082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F00AtanArgument = N3.frac (985642978715362647909) (602145398237500000000) := by simp only [q11EdgeS005G004082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (602145398237500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 602145398237500000000 ≤ (985642978715362647909 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082F00AtanPositive.lo = N3.frac (3015021967541921345009657191573481205111619927206635629941635782525205086041439115463588657327787240603525546818200482777364689113986695155134729439433511660882461022987700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02f6a27d2f882715
  have hBridge10 : q11EdgeS005G004082F00AtanPositive.hi = N3.frac (15075109837723044487939509357723903472332952299021763632021855566596722853077615427738826247974112474011143137796178950968868596793249759774743341006320665636256843928827038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b06867329721a69
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1124128318322 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3015021967541921345009657191573481205111619927206635629941635782525205086041439115463588657327787240603525546818200482777364689113986695155134729439433511660882461022987700901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2290058947961271349646955095009102229345420667604704929272868246946087884952534896664340663665623937797342019564669099115742675415494524545357058478374859194081172486331826176 rfl
  have hInt13 : (3015021967541921345009657191573481205111619927206635629941635782525205086041439115463588657327787240603525546818200482777364689113986695155134729439433511660882461022987700901 : Int) * 1099511627776 < ((1124128318322 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 658938650692362861047927502862881846886552151675492139572628946571719052228436409829997362510783117379891794165849768856461151006693626056386612026893979205918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G004082F00AtanPositive.lo) = N3.frac (1124128318322) 1099511627776 := root129_rdn_cert (1124128318322 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1124128318324 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15075109837723044487939509357723903472332952299021763632021855566596722853077615427738826247974112474011143137796178950968868596793249759774743341006320665636256843928827038407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11480283296735154095038794999091763630715211808055215736787472493364944795665281471672945235415898681508976913693040640394259349671153779489909870310359175805000089241839992831 rfl
  have hInt17 : (15075109837723044487939509357723903472332952299021763632021855566596722853077615427738826247974112474011143137796178950968868596793249759774743341006320665636256843928827038407 : Int) * 1099511627776 ≤ (1124128318324 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3264704696533016958435617990268156750444652288345769607440013474224089890239575060798744895466136594377192154959553699466759782439786973518808482215985016194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G004082F00AtanPositive.hi) = N3.frac (1124128318324) 1099511627776 := root129_rup_cert (1124128318324 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082F00AtanValue.lo = N3.frac (562064159161) (549755813888) := by simp only [q11EdgeS005G004082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082F00AtanValue.hi = N3.frac (281032079581) (274877906944) := by simp only [q11EdgeS005G004082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1124128318322 : Int) * 549755813888 = (562064159161 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082F00AtanPositive.lo) = q11EdgeS005G004082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1124128318324 : Int) * 274877906944 = (281032079581 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082F00AtanPositive.hi) = q11EdgeS005G004082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082F00 : EV := ⟨⟨((805137553709 : Rat) / 1099511627776), ((402568776857 : Rat) / 549755813888)⟩, ⟨((1697528993697 : Rat) / 2199023255552), ((1697528993699 : Rat) / 2199023255552)⟩, ⟨((562064159161 : Rat) / 549755813888), ((281032079581 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G004082F00AtU_exact : edge q11EdgeS005G004082F00U q11EdgeS005G004082Y = q11EdgeS005G004082F00 := by
  refine q11Edge082_exact q11EdgeS005G004082F00U q11EdgeS005G004082Y q11EdgeS005G004082F00LogArgument q11EdgeS005G004082F00AtanArgument q11EdgeS005G004082F00LogValue q11EdgeS005G004082F00AtanValue q11EdgeS005G004082F00
    q11EdgeS005G004082F00LogArgument_exact q11EdgeS005G004082F00AtanArgument_exact q11EdgeS005G004082F00LogValue_exact q11EdgeS005G004082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082F00U = N3.frac (985642978715362647909) (533749224457869205000) := by simp only [q11EdgeS005G004082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (533749224457869205000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 533749224457869205000 ≤ (985642978715362647909 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082F00LogValue.lo = N3.frac (1697528993697) (1099511627776) := by simp only [q11EdgeS005G004082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082F00LogValue.hi = N3.frac (1697528993699) (1099511627776) := by simp only [q11EdgeS005G004082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1697528993697 : Int) * (2199023255552 : Int) = (1697528993697 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.lo) = N3.frac (1697528993697) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1697528993699 : Int) * (2199023255552 : Int) = (1697528993699 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.hi) = N3.frac (1697528993699) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082F00AtanValue.lo = N3.frac (562064159161) (549755813888) := by simp only [q11EdgeS005G004082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082F00AtanValue.hi = N3.frac (281032079581) (274877906944) := by simp only [q11EdgeS005G004082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1697528993697 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-501494261855 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.lo) - (1 : Rat)) = N3.frac (-501494261855) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (234745391443139744288821215232000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (985642978715362647909 : Int) * (-501494261855 : Int) * (234745391443139744288821215232000 : Int) = (-98858859612684853452352442842239 : Int) * 533749224457869205000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.lo) - (1 : Rat))) = N3.frac (-98858859612684853452352442842239) (234745391443139744288821215232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (562064159161 : Int) * (1833948370649529252256415744 : Int) = (2115277168456412055492109375 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082F00AtanValue.lo) = N3.frac (2115277168456412055492109375) (1833948370649529252256415744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (234745391443139744288821215232000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (234745391443139744288821215232000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-98858859612684853452352442842239 : Int) * 1833948370649529252256415744 + (2115277168456412055492109375 : Int) * 234745391443139744288821215232000) * (234745391443139744288821215232000 : Int) = (171896617949735889650637557157761 : Int) * 234745391443139744288821215232000 * 1833948370649529252256415744 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F00AtanValue.lo)) = N3.frac (171896617949735889650637557157761) (234745391443139744288821215232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1697528993699 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-501494261853 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.hi) - (1 : Rat)) = N3.frac (-501494261853) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (985642978715362647909 : Int) * (-501494261853 : Int) * (1173726957215698721444106076160000 : Int) = (-494294298061452981304331488915377 : Int) * 533749224457869205000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.hi) - (1 : Rat))) = N3.frac (-494294298061452981304331488915377) (1173726957215698721444106076160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (916974185324764626128207872 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (281032079581 : Int) * (916974185324764626128207872 : Int) = (1057638584230087732115546875 : Int) * 106749844891573841 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082F00AtanValue.hi) = N3.frac (1057638584230087732115546875) (916974185324764626128207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (916974185324764626128207872 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1173726957215698721444106076160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-494294298061452981304331488915377 : Int) * 916974185324764626128207872 + (1057638584230087732115546875 : Int) * 1173726957215698721444106076160000) * (1173726957215698721444106076160000 : Int) = (859483089753059315803568511084623 : Int) * 1173726957215698721444106076160000 * 916974185324764626128207872 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F00AtanValue.hi)) = N3.frac (859483089753059315803568511084623) (1173726957215698721444106076160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (234745391443139744288821215232000 : Nat) := by decide +kernel
  have hInt79 : (805137553709 : Int) * 234745391443139744288821215232000 ≤ (171896617949735889650637557157761 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (171896617949735889650637557157761 : Int) * 1099511627776 < ((805137553709 : Int)+1) * 234745391443139744288821215232000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F00AtanValue.lo))) = N3.frac (805137553709) 1099511627776 := root129_rdn_cert (805137553709 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1173726957215698721444106076160000 : Nat) := by decide +kernel
  have hInt83 : ((805137553714 : Int)-1) * 1173726957215698721444106076160000 < (859483089753059315803568511084623 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (859483089753059315803568511084623 : Int) * 1099511627776 ≤ (805137553714 : Int) * 1173726957215698721444106076160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F00AtanValue.hi))) = N3.frac (805137553714) 1099511627776 := root129_rup_cert (805137553714 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082F00.g.lo = N3.frac (805137553709) (1099511627776) := by simp only [q11EdgeS005G004082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (805137553709 : Int) * 1099511627776 = (805137553709 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F00AtanValue.lo))) = q11EdgeS005G004082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082F00.g.hi = N3.frac (402568776857) (549755813888) := by simp only [q11EdgeS005G004082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (805137553714 : Int) * 549755813888 = (402568776857 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082F00AtanValue.hi))) = q11EdgeS005G004082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082F00.l.lo = N3.frac (1697528993697) (2199023255552) := by simp only [q11EdgeS005G004082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1697528993697 : Int) * 2199023255552 = (1697528993697 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.lo) = q11EdgeS005G004082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082F00.l.hi = N3.frac (1697528993699) (2199023255552) := by simp only [q11EdgeS005G004082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1697528993699 : Int) * 2199023255552 = (1697528993699 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082F00LogValue.hi) = q11EdgeS005G004082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082F00.a.lo = N3.frac (562064159161) (549755813888) := by simp only [q11EdgeS005G004082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (562064159161 : Int) * 549755813888 = (562064159161 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082F00AtanValue.lo = q11EdgeS005G004082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082F00.a.hi = N3.frac (281032079581) (274877906944) := by simp only [q11EdgeS005G004082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (281032079581 : Int) * 274877906944 = (281032079581 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082F00AtanValue.hi = q11EdgeS005G004082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082F00_exact : edge (q11EdgeS005G004082X + frequencyEdge 0) q11EdgeS005G004082Y = q11EdgeS005G004082F00 := by
  rw [q11EdgeS005G004082F00U_exact]
  exact q11EdgeS005G004082F00AtU_exact

end Li2Lean.P0.Q11Data
end
