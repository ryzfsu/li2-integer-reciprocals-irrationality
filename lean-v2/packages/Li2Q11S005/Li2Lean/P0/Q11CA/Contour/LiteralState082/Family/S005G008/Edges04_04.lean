/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G008.Coordinates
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

def q11EdgeS005G008082P04U : Rat := ((888630452287904406691 : Rat) / 2562896631539764045000)
def q11EdgeS005G008082P04LogArgument : Rat := ((9395865612555501335664744256056096725569481 : Rat) / 6568439143957869066222210014274762025000000)
def q11EdgeS005G008082P04AtanArgument : Rat := ((888630452287904406691 : Rat) / 2933632821575000000000)
theorem q11EdgeS005G008082P04U_exact : q11EdgeS005G008082X - pinnedEdge 4 = q11EdgeS005G008082P04U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 32 - (24 : Int) * 2562896631539764045000) * (2562896631539764045000 : Int) = (888630452287904406691 : Int) * 2562896631539764045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X - pinnedEdge 4) = N3.frac (888630452287904406691) (2562896631539764045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082P04U = N3.frac (888630452287904406691) (2562896631539764045000) := by simp only [q11EdgeS005G008082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (888630452287904406691 : Int) * 2562896631539764045000 = (888630452287904406691 : Int) * 2562896631539764045000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X - pinnedEdge 4) = q11EdgeS005G008082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082P04LogArgument_exact : q11EdgeS005G008082P04U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082P04LogArgument := by
  have hBridge1 : q11EdgeS005G008082P04U = N3.frac (888630452287904406691) (2562896631539764045000) := by simp only [q11EdgeS005G008082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (888630452287904406691 : Int) * (888630452287904406691 : Int) * (6568439143957869066222210014274762025000000 : Int) = (789664080733405550184119256056096725569481 : Int) * 2562896631539764045000 * 2562896631539764045000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P04U * q11EdgeS005G008082P04U) = N3.frac (789664080733405550184119256056096725569481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04U ^ 2) = (q11EdgeS005G008082P04U * q11EdgeS005G008082P04U) := pow_two q11EdgeS005G008082P04U
  have hBridge8 : (q11EdgeS005G008082P04U ^ 2) = N3.frac (789664080733405550184119256056096725569481) (6568439143957869066222210014274762025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (262737565758314762648888400570990481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (586726564315000000 : Int) * (586726564315000000 : Int) * (262737565758314762648888400570990481 : Int) = (344248061272883831419225000000000000 : Int) * 512579326307952809 * 512579326307952809 := by decide +kernel
  have hBridge14 : (q11EdgeS005G008082Y * q11EdgeS005G008082Y) = N3.frac (344248061272883831419225000000000000) (262737565758314762648888400570990481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G008082Y ^ 2) = (q11EdgeS005G008082Y * q11EdgeS005G008082Y) := pow_two q11EdgeS005G008082Y
  have hBridge16 : (q11EdgeS005G008082Y ^ 2) = N3.frac (344248061272883831419225000000000000) (262737565758314762648888400570990481) := hBridge15.trans hBridge14
  have hInt17 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (262737565758314762648888400570990481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((789664080733405550184119256056096725569481 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 6568439143957869066222210014274762025000000) * (6568439143957869066222210014274762025000000 : Int) = (9395865612555501335664744256056096725569481 : Int) * 6568439143957869066222210014274762025000000 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082P04U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (9395865612555501335664744256056096725569481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082P04LogArgument = N3.frac (9395865612555501335664744256056096725569481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9395865612555501335664744256056096725569481 : Int) * 6568439143957869066222210014274762025000000 = (9395865612555501335664744256056096725569481 : Int) * 6568439143957869066222210014274762025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082P04U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082P04AtanArgument_exact : q11EdgeS005G008082P04U / q11EdgeS005G008082Y = q11EdgeS005G008082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G008082P04U = N3.frac (888630452287904406691) (2562896631539764045000) := by simp only [q11EdgeS005G008082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (888630452287904406691 : Int) * 512579326307952809 * (2933632821575000000000 : Int) = (888630452287904406691 : Int) * 2562896631539764045000 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P04U / q11EdgeS005G008082Y) = N3.frac (888630452287904406691) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082P04AtanArgument = N3.frac (888630452287904406691) (2933632821575000000000) := by simp only [q11EdgeS005G008082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (888630452287904406691 : Int) * 2933632821575000000000 = (888630452287904406691 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P04U / q11EdgeS005G008082Y) = q11EdgeS005G008082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082P04LogK : Int := 1
def q11EdgeS005G008082P04LogDown : Rat := ((786401705763 : Rat) / 1099511627776)
def q11EdgeS005G008082P04LogUp : Rat := ((196600426441 : Rat) / 274877906944)
def q11EdgeS005G008082P04LogY : Rat := ((-313109922013 : Rat) / 1885913333539)
theorem q11EdgeS005G008082P04LogK_exact : logRed q11EdgeS005G008082P04LogArgument = q11EdgeS005G008082P04LogK := by
  have hBridge1 : q11EdgeS005G008082P04LogArgument = N3.frac (9395865612555501335664744256056096725569481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (6568439143957869066222210014274762025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (315901024998041479763877147673773161868921 : Int) * 9395865612555501335664744256056096725569481 + (-451882633407735502297700153737049387005520 : Int) * 6568439143957869066222210014274762025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082P04LogArgument.num = (9395865612555501335664744256056096725569481 : Int) ∧ q11EdgeS005G008082P04LogArgument.den = (6568439143957869066222210014274762025000000 : Nat) := N3.canonical hInt2 (315901024998041479763877147673773161868921) (-451882633407735502297700153737049387005520) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9395865612555501335664744256056096725569481 := by decide +kernel
  have hInt6 : (9395865612555501335664744256056096725569481 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 9395865612555501335664744256056096725569481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6568439143957869066222210014274762025000000 := by decide +kernel
  have hInt9 : (6568439143957869066222210014274762025000000 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 6568439143957869066222210014274762025000000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9395865612555501335664744256056096725569481 : Int) * 1 * (6568439143957869066222210014274762025000000 : Int) = (9395865612555501335664744256056096725569481 : Int) * 6568439143957869066222210014274762025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P04LogArgument / pow2z (0 : Int)) = N3.frac (9395865612555501335664744256056096725569481) (6568439143957869066222210014274762025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 6568439143957869066222210014274762025000000 < (9395865612555501335664744256056096725569481 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G008082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 142 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9395865612555501335664744256056096725569481 : Int) - (Nat.log2 6568439143957869066222210014274762025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G008082P04LogArgument (0) he hBridge42
theorem q11EdgeS005G008082P04LogDown_exact : rdn (q11EdgeS005G008082P04LogArgument / pow2z q11EdgeS005G008082P04LogK) = q11EdgeS005G008082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P04LogArgument = N3.frac (9395865612555501335664744256056096725569481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9395865612555501335664744256056096725569481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (9395865612555501335664744256056096725569481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P04LogArgument / pow2z q11EdgeS005G008082P04LogK) = N3.frac (9395865612555501335664744256056096725569481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13136878287915738132444420028549524050000000 : Nat) := by decide +kernel
  have hInt17 : (786401705763 : Int) * 13136878287915738132444420028549524050000000 ≤ (9395865612555501335664744256056096725569481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (9395865612555501335664744256056096725569481 : Int) * 1099511627776 < ((786401705763 : Int)+1) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082P04LogArgument / pow2z q11EdgeS005G008082P04LogK)) = N3.frac (786401705763) 1099511627776 := root129_rdn_cert (786401705763 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P04LogDown = N3.frac (786401705763) (1099511627776) := by simp only [q11EdgeS005G008082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (786401705763 : Int) * 1099511627776 = (786401705763 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082P04LogArgument / pow2z q11EdgeS005G008082P04LogK)) = q11EdgeS005G008082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P04LogUp_exact : rup (q11EdgeS005G008082P04LogArgument / pow2z q11EdgeS005G008082P04LogK) = q11EdgeS005G008082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G008082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P04LogArgument = N3.frac (9395865612555501335664744256056096725569481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6568439143957869066222210014274762025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13136878287915738132444420028549524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9395865612555501335664744256056096725569481 : Int) * 1 * (13136878287915738132444420028549524050000000 : Int) = (9395865612555501335664744256056096725569481 : Int) * 6568439143957869066222210014274762025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P04LogArgument / pow2z q11EdgeS005G008082P04LogK) = N3.frac (9395865612555501335664744256056096725569481) (13136878287915738132444420028549524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13136878287915738132444420028549524050000000 : Nat) := by decide +kernel
  have hInt17 : ((786401705764 : Int)-1) * 13136878287915738132444420028549524050000000 < (9395865612555501335664744256056096725569481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (9395865612555501335664744256056096725569481 : Int) * 1099511627776 ≤ (786401705764 : Int) * 13136878287915738132444420028549524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082P04LogArgument / pow2z q11EdgeS005G008082P04LogK)) = N3.frac (786401705764) 1099511627776 := root129_rup_cert (786401705764 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P04LogUp = N3.frac (196600426441) (274877906944) := by simp only [q11EdgeS005G008082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (786401705764 : Int) * 274877906944 = (196600426441 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082P04LogArgument / pow2z q11EdgeS005G008082P04LogK)) = q11EdgeS005G008082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P04LogY_exact : logCoordinate q11EdgeS005G008082P04LogDown = q11EdgeS005G008082P04LogY := by
  have hBridge1 : q11EdgeS005G008082P04LogDown = N3.frac (786401705763) (1099511627776) := by simp only [q11EdgeS005G008082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((786401705763 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-313109922013 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082P04LogDown - (1 : Rat)) = N3.frac (-313109922013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((786401705763 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1885913333539 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P04LogDown + (1 : Rat)) = N3.frac (1885913333539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-313109922013 : Int) * 1099511627776 * (1885913333539 : Int) = (-313109922013 : Int) * 1099511627776 * (1885913333539 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082P04LogDown - (1 : Rat)) / (q11EdgeS005G008082P04LogDown + (1 : Rat))) = N3.frac (-313109922013) (1885913333539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082P04LogDown = ((q11EdgeS005G008082P04LogDown - (1 : Rat)) / (q11EdgeS005G008082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082P04LogDown = N3.frac (-313109922013) (1885913333539) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-313109922013 : Int) * 1885913333539 = (-313109922013 : Int) * 1885913333539 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082P04LogDown = q11EdgeS005G008082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082P04LogH0 : Rat := ((284355324450099015387707254248244307613370949569041608294235510471242309382341230674022231806067497249893011689740085924486484 : Rat) / 281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495)
def q11EdgeS005G008082P04LogH1 : Rat := ((26848736672759120081132854892297186831577601087241352665882910497364199482668881164449530010638695781 : Rat) / 79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095)
def q11EdgeS005G008082P04LogH2 : Rat := ((4543777776413050216456775447982457309530122940823338798149886399279841250464 : Rat) / 22270788062466588890627714117695845138637129509119586876015112203157362916695)
def q11EdgeS005G008082P04LogH3 : Rat := ((1279794117328128271408372252600191668233660261087775 : Rat) / 8766377303204867980621312838480571826419149124092613)
def q11EdgeS005G008082P04LogH4 : Rat := ((40005700527188900562659252 : Rat) / 352110241060398162764187579)
def q11EdgeS005G008082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P04LogP1 : Rat := ((98037823262986941972169 : Rat) / 3556669101620183462264521)
def q11EdgeS005G008082P04LogP2 : Rat := ((9611414790144663605919682344046984835170564561 : Rat) / 12649895098419722915759470185397650543173375359441)
def q11EdgeS005G008082P04LogP3 : Rat := ((942282184503461258677917104176897627410093750046099890363330479702809 : Rat) / 44991491035286038162884270944840091189165918200241589648515378188196692761)
def q11EdgeS005G008082P04LogP4 : Rat := ((92379294268211587943043260426227802151863342633714480281245449295263627088539957139469122721 : Rat) / 160019846001023331313344145016691412879330016249785454441280092278134275993849126668187295947832481)
def q11EdgeS005G008082P04LogP5 : Rat := ((9056664924626390286453094430335846354203826807689668169800020159009663171714379918973864734705572923669944027551849 : Rat) / 569137641917859758986206984400848948716165345186574330635105578213114738891323888352810034081320180397610472174045817706601)
def q11EdgeS005G008082P04LogP6 : Rat := ((887895715232615005026306601979077798037610273078171043927669534831054111640753689984901829072168472381244747115402492663093302724962490481 : Rat) / 2024234265578223938107232909745194093208207856906636845715221193471034249528104705910971849428007497543791862650128548594657181917552482178229803121)
theorem q11EdgeS005G008082P04LogH6_exact : hsum (q11EdgeS005G008082P04LogY ^ 2) 6 0 = q11EdgeS005G008082P04LogH6 := by
  have hBridge1 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge8 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082P04LogH5_exact : hsum (q11EdgeS005G008082P04LogY ^ 2) 5 1 = q11EdgeS005G008082P04LogH5 := by
  have hBridge1 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge8 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98037823262986941972169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3556669101620183462264521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH6)) = q11EdgeS005G008082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P04LogY ^ 2) 5 0 q11EdgeS005G008082P04LogH6 q11EdgeS005G008082P04LogH5 q11EdgeS005G008082P04LogH6_exact hBridge32
theorem q11EdgeS005G008082P04LogH4_exact : hsum (q11EdgeS005G008082P04LogY ^ 2) 4 2 = q11EdgeS005G008082P04LogH4 := by
  have hBridge1 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge8 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P04LogH4 = N3.frac (40005700527188900562659252) (352110241060398162764187579) := by simp only [q11EdgeS005G008082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39123360117822018084909731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98037823262986941972169 : Int) * (1 : Int) * (39123360117822018084909731 : Int) = (98037823262986941972169 : Int) * 3556669101620183462264521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH5) = N3.frac (98037823262986941972169) (39123360117822018084909731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39123360117822018084909731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (352110241060398162764187579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39123360117822018084909731 + (98037823262986941972169 : Int) * 9) * (352110241060398162764187579 : Int) = (40005700527188900562659252 : Int) * 9 * 39123360117822018084909731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH5)) = N3.frac (40005700527188900562659252) (352110241060398162764187579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352110241060398162764187579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (352110241060398162764187579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40005700527188900562659252 : Int) * 352110241060398162764187579 = (40005700527188900562659252 : Int) * 352110241060398162764187579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH5)) = q11EdgeS005G008082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P04LogY ^ 2) 4 1 q11EdgeS005G008082P04LogH5 q11EdgeS005G008082P04LogH4 q11EdgeS005G008082P04LogH5_exact hBridge32
theorem q11EdgeS005G008082P04LogH3_exact : hsum (q11EdgeS005G008082P04LogY ^ 2) 3 3 = q11EdgeS005G008082P04LogH3 := by
  have hBridge1 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge8 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P04LogH3 = N3.frac (1279794117328128271408372252600191668233660261087775) (8766377303204867980621312838480571826419149124092613) := by simp only [q11EdgeS005G008082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P04LogH4 = N3.frac (40005700527188900562659252) (352110241060398162764187579) := by simp only [q11EdgeS005G008082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (352110241060398162764187579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1252339614743552568660187548354367403774164160584659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98037823262986941972169 : Int) * (40005700527188900562659252 : Int) * (1252339614743552568660187548354367403774164160584659 : Int) = (3922071797796528964026386320832037779928014357588 : Int) * 3556669101620183462264521 * 352110241060398162764187579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH4) = N3.frac (3922071797796528964026386320832037779928014357588) (1252339614743552568660187548354367403774164160584659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1252339614743552568660187548354367403774164160584659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8766377303204867980621312838480571826419149124092613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1252339614743552568660187548354367403774164160584659 + (3922071797796528964026386320832037779928014357588 : Int) * 7) * (8766377303204867980621312838480571826419149124092613 : Int) = (1279794117328128271408372252600191668233660261087775 : Int) * 7 * 1252339614743552568660187548354367403774164160584659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH4)) = N3.frac (1279794117328128271408372252600191668233660261087775) (8766377303204867980621312838480571826419149124092613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8766377303204867980621312838480571826419149124092613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8766377303204867980621312838480571826419149124092613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1279794117328128271408372252600191668233660261087775 : Int) * 8766377303204867980621312838480571826419149124092613 = (1279794117328128271408372252600191668233660261087775 : Int) * 8766377303204867980621312838480571826419149124092613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH4)) = q11EdgeS005G008082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P04LogY ^ 2) 3 2 q11EdgeS005G008082P04LogH4 q11EdgeS005G008082P04LogH3 q11EdgeS005G008082P04LogH4_exact hBridge32
theorem q11EdgeS005G008082P04LogH2_exact : hsum (q11EdgeS005G008082P04LogY ^ 2) 2 4 = q11EdgeS005G008082P04LogH2 := by
  have hBridge1 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge8 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P04LogH2 = N3.frac (4543777776413050216456775447982457309530122940823338798149886399279841250464) (22270788062466588890627714117695845138637129509119586876015112203157362916695) := by simp only [q11EdgeS005G008082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P04LogH3 = N3.frac (1279794117328128271408372252600191668233660261087775) (8766377303204867980621312838480571826419149124092613) := by simp only [q11EdgeS005G008082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8766377303204867980621312838480571826419149124092613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4454157612493317778125542823539169027727425901823917375203022440631472583339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98037823262986941972169 : Int) * (1279794117328128271408372252600191668233660261087775 : Int) * (4454157612493317778125542823539169027727425901823917375203022440631472583339 : Int) = (17924032783946487666246524888657656360539407799884284589372791729673733425 : Int) * 3556669101620183462264521 * 8766377303204867980621312838480571826419149124092613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH3) = N3.frac (17924032783946487666246524888657656360539407799884284589372791729673733425) (4454157612493317778125542823539169027727425901823917375203022440631472583339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4454157612493317778125542823539169027727425901823917375203022440631472583339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22270788062466588890627714117695845138637129509119586876015112203157362916695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4454157612493317778125542823539169027727425901823917375203022440631472583339 + (17924032783946487666246524888657656360539407799884284589372791729673733425 : Int) * 5) * (22270788062466588890627714117695845138637129509119586876015112203157362916695 : Int) = (4543777776413050216456775447982457309530122940823338798149886399279841250464 : Int) * 5 * 4454157612493317778125542823539169027727425901823917375203022440631472583339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH3)) = N3.frac (4543777776413050216456775447982457309530122940823338798149886399279841250464) (22270788062466588890627714117695845138637129509119586876015112203157362916695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22270788062466588890627714117695845138637129509119586876015112203157362916695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22270788062466588890627714117695845138637129509119586876015112203157362916695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4543777776413050216456775447982457309530122940823338798149886399279841250464 : Int) * 22270788062466588890627714117695845138637129509119586876015112203157362916695 = (4543777776413050216456775447982457309530122940823338798149886399279841250464 : Int) * 22270788062466588890627714117695845138637129509119586876015112203157362916695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH3)) = q11EdgeS005G008082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P04LogY ^ 2) 2 3 q11EdgeS005G008082P04LogH3 q11EdgeS005G008082P04LogH2 q11EdgeS005G008082P04LogH3_exact hBridge32
theorem q11EdgeS005G008082P04LogH1_exact : hsum (q11EdgeS005G008082P04LogY ^ 2) 1 5 = q11EdgeS005G008082P04LogH1 := by
  have hBridge1 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge8 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P04LogH1 = N3.frac (26848736672759120081132854892297186831577601087241352665882910497364199482668881164449530010638695781) (79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095) := by simp only [q11EdgeS005G008082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P04LogH2 = N3.frac (4543777776413050216456775447982457309530122940823338798149886399279841250464) (22270788062466588890627714117695845138637129509119586876015112203157362916695) := by simp only [q11EdgeS005G008082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22270788062466588890627714117695845138637129509119586876015112203157362916695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98037823262986941972169 : Int) * (4543777776413050216456775447982457309530122940823338798149886399279841250464 : Int) * (79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 : Int) = (445462082590270414431070964543103706488148406026752683071695271472043943683775264198626179246336416 : Int) * 3556669101620183462264521 * 22270788062466588890627714117695845138637129509119586876015112203157362916695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH2) = N3.frac (445462082590270414431070964543103706488148406026752683071695271472043943683775264198626179246336416) (79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 + (445462082590270414431070964543103706488148406026752683071695271472043943683775264198626179246336416 : Int) * 3) * (79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 : Int) = (26848736672759120081132854892297186831577601087241352665882910497364199482668881164449530010638695781 : Int) * 3 * 79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH2)) = N3.frac (26848736672759120081132854892297186831577601087241352665882910497364199482668881164449530010638695781) (79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26848736672759120081132854892297186831577601087241352665882910497364199482668881164449530010638695781 : Int) * 79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 = (26848736672759120081132854892297186831577601087241352665882910497364199482668881164449530010638695781 : Int) * 79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH2)) = q11EdgeS005G008082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P04LogY ^ 2) 1 4 q11EdgeS005G008082P04LogH2 q11EdgeS005G008082P04LogH1 q11EdgeS005G008082P04LogH2_exact hBridge32
theorem q11EdgeS005G008082P04LogH0_exact : hsum (q11EdgeS005G008082P04LogY ^ 2) 0 6 = q11EdgeS005G008082P04LogH0 := by
  have hBridge1 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge8 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P04LogH0 = N3.frac (284355324450099015387707254248244307613370949569041608294235510471242309382341230674022231806067497249893011689740085924486484) (281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495) := by simp only [q11EdgeS005G008082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P04LogH1 = N3.frac (26848736672759120081132854892297186831577601087241352665882910497364199482668881164449530010638695781) (79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095) := by simp only [q11EdgeS005G008082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (98037823262986941972169 : Int) * (26848736672759120081132854892297186831577601087241352665882910497364199482668881164449530010638695781 : Int) * (281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 : Int) = (2632191700758434689534796969824077998869103701687314629858249255750513631135905939381264935814007953075827963587406159718989 : Int) * 3556669101620183462264521 * 79209823770506549000105351783262249375268358043643799948433645677676466616955317700752711494177078095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH1) = N3.frac (2632191700758434689534796969824077998869103701687314629858249255750513631135905939381264935814007953075827963587406159718989) (281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 + (2632191700758434689534796969824077998869103701687314629858249255750513631135905939381264935814007953075827963587406159718989 : Int) * 1) * (281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 : Int) = (284355324450099015387707254248244307613370949569041608294235510471242309382341230674022231806067497249893011689740085924486484 : Int) * 1 * 281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH1)) = N3.frac (284355324450099015387707254248244307613370949569041608294235510471242309382341230674022231806067497249893011689740085924486484) (281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (284355324450099015387707254248244307613370949569041608294235510471242309382341230674022231806067497249893011689740085924486484 : Int) * 281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 = (284355324450099015387707254248244307613370949569041608294235510471242309382341230674022231806067497249893011689740085924486484 : Int) * 281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P04LogY ^ 2) * q11EdgeS005G008082P04LogH1)) = q11EdgeS005G008082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P04LogY ^ 2) 0 5 q11EdgeS005G008082P04LogH1 q11EdgeS005G008082P04LogH0 q11EdgeS005G008082P04LogH1_exact hBridge32
theorem q11EdgeS005G008082P04LogP0_exact : (q11EdgeS005G008082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P04LogP0 := by
  have hBridge1 : q11EdgeS005G008082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082P04LogP1_exact : (q11EdgeS005G008082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P04LogP1 := by
  have hBridge1 : q11EdgeS005G008082P04LogP1 = N3.frac (98037823262986941972169) (3556669101620183462264521) := by simp only [q11EdgeS005G008082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge10 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (98037823262986941972169 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1 * 3556669101620183462264521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P04LogP0 * (q11EdgeS005G008082P04LogY ^ 2)) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (98037823262986941972169 : Int) * 3556669101620183462264521 = (98037823262986941972169 : Int) * 3556669101620183462264521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P04LogP0 * (q11EdgeS005G008082P04LogY ^ 2)) = q11EdgeS005G008082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P04LogY ^ 2) 0 q11EdgeS005G008082P04LogP0 q11EdgeS005G008082P04LogP1 q11EdgeS005G008082P04LogP0_exact hBridge19
theorem q11EdgeS005G008082P04LogP2_exact : (q11EdgeS005G008082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P04LogP2 := by
  have hBridge1 : q11EdgeS005G008082P04LogP2 = N3.frac (9611414790144663605919682344046984835170564561) (12649895098419722915759470185397650543173375359441) := by simp only [q11EdgeS005G008082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P04LogP1 = N3.frac (98037823262986941972169) (3556669101620183462264521) := by simp only [q11EdgeS005G008082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge10 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge9.trans hBridge8
  have hInt11 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12649895098419722915759470185397650543173375359441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (98037823262986941972169 : Int) * (98037823262986941972169 : Int) * (12649895098419722915759470185397650543173375359441 : Int) = (9611414790144663605919682344046984835170564561 : Int) * 3556669101620183462264521 * 3556669101620183462264521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P04LogP1 * (q11EdgeS005G008082P04LogY ^ 2)) = N3.frac (9611414790144663605919682344046984835170564561) (12649895098419722915759470185397650543173375359441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12649895098419722915759470185397650543173375359441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12649895098419722915759470185397650543173375359441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9611414790144663605919682344046984835170564561 : Int) * 12649895098419722915759470185397650543173375359441 = (9611414790144663605919682344046984835170564561 : Int) * 12649895098419722915759470185397650543173375359441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P04LogP1 * (q11EdgeS005G008082P04LogY ^ 2)) = q11EdgeS005G008082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P04LogY ^ 2) 1 q11EdgeS005G008082P04LogP1 q11EdgeS005G008082P04LogP2 q11EdgeS005G008082P04LogP1_exact hBridge19
theorem q11EdgeS005G008082P04LogP3_exact : (q11EdgeS005G008082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P04LogP3 := by
  have hBridge1 : q11EdgeS005G008082P04LogP3 = N3.frac (942282184503461258677917104176897627410093750046099890363330479702809) (44991491035286038162884270944840091189165918200241589648515378188196692761) := by simp only [q11EdgeS005G008082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P04LogP2 = N3.frac (9611414790144663605919682344046984835170564561) (12649895098419722915759470185397650543173375359441) := by simp only [q11EdgeS005G008082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge10 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge9.trans hBridge8
  have hInt11 : (12649895098419722915759470185397650543173375359441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (44991491035286038162884270944840091189165918200241589648515378188196692761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9611414790144663605919682344046984835170564561 : Int) * (98037823262986941972169 : Int) * (44991491035286038162884270944840091189165918200241589648515378188196692761 : Int) = (942282184503461258677917104176897627410093750046099890363330479702809 : Int) * 12649895098419722915759470185397650543173375359441 * 3556669101620183462264521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P04LogP2 * (q11EdgeS005G008082P04LogY ^ 2)) = N3.frac (942282184503461258677917104176897627410093750046099890363330479702809) (44991491035286038162884270944840091189165918200241589648515378188196692761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44991491035286038162884270944840091189165918200241589648515378188196692761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (44991491035286038162884270944840091189165918200241589648515378188196692761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (942282184503461258677917104176897627410093750046099890363330479702809 : Int) * 44991491035286038162884270944840091189165918200241589648515378188196692761 = (942282184503461258677917104176897627410093750046099890363330479702809 : Int) * 44991491035286038162884270944840091189165918200241589648515378188196692761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P04LogP2 * (q11EdgeS005G008082P04LogY ^ 2)) = q11EdgeS005G008082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P04LogY ^ 2) 2 q11EdgeS005G008082P04LogP2 q11EdgeS005G008082P04LogP3 q11EdgeS005G008082P04LogP2_exact hBridge19
theorem q11EdgeS005G008082P04LogP4_exact : (q11EdgeS005G008082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P04LogP4 := by
  have hBridge1 : q11EdgeS005G008082P04LogP4 = N3.frac (92379294268211587943043260426227802151863342633714480281245449295263627088539957139469122721) (160019846001023331313344145016691412879330016249785454441280092278134275993849126668187295947832481) := by simp only [q11EdgeS005G008082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P04LogP3 = N3.frac (942282184503461258677917104176897627410093750046099890363330479702809) (44991491035286038162884270944840091189165918200241589648515378188196692761) := by simp only [q11EdgeS005G008082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge10 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge9.trans hBridge8
  have hInt11 : (44991491035286038162884270944840091189165918200241589648515378188196692761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (160019846001023331313344145016691412879330016249785454441280092278134275993849126668187295947832481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (942282184503461258677917104176897627410093750046099890363330479702809 : Int) * (98037823262986941972169 : Int) * (160019846001023331313344145016691412879330016249785454441280092278134275993849126668187295947832481 : Int) = (92379294268211587943043260426227802151863342633714480281245449295263627088539957139469122721 : Int) * 44991491035286038162884270944840091189165918200241589648515378188196692761 * 3556669101620183462264521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P04LogP3 * (q11EdgeS005G008082P04LogY ^ 2)) = N3.frac (92379294268211587943043260426227802151863342633714480281245449295263627088539957139469122721) (160019846001023331313344145016691412879330016249785454441280092278134275993849126668187295947832481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (160019846001023331313344145016691412879330016249785454441280092278134275993849126668187295947832481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (160019846001023331313344145016691412879330016249785454441280092278134275993849126668187295947832481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (92379294268211587943043260426227802151863342633714480281245449295263627088539957139469122721 : Int) * 160019846001023331313344145016691412879330016249785454441280092278134275993849126668187295947832481 = (92379294268211587943043260426227802151863342633714480281245449295263627088539957139469122721 : Int) * 160019846001023331313344145016691412879330016249785454441280092278134275993849126668187295947832481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P04LogP3 * (q11EdgeS005G008082P04LogY ^ 2)) = q11EdgeS005G008082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P04LogY ^ 2) 3 q11EdgeS005G008082P04LogP3 q11EdgeS005G008082P04LogP4 q11EdgeS005G008082P04LogP3_exact hBridge19
theorem q11EdgeS005G008082P04LogP5_exact : (q11EdgeS005G008082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P04LogP5 := by
  have hBridge1 : q11EdgeS005G008082P04LogP5 = N3.frac (9056664924626390286453094430335846354203826807689668169800020159009663171714379918973864734705572923669944027551849) (569137641917859758986206984400848948716165345186574330635105578213114738891323888352810034081320180397610472174045817706601) := by simp only [q11EdgeS005G008082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P04LogP4 = N3.frac (92379294268211587943043260426227802151863342633714480281245449295263627088539957139469122721) (160019846001023331313344145016691412879330016249785454441280092278134275993849126668187295947832481) := by simp only [q11EdgeS005G008082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge10 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge9.trans hBridge8
  have hInt11 : (160019846001023331313344145016691412879330016249785454441280092278134275993849126668187295947832481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (569137641917859758986206984400848948716165345186574330635105578213114738891323888352810034081320180397610472174045817706601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (92379294268211587943043260426227802151863342633714480281245449295263627088539957139469122721 : Int) * (98037823262986941972169 : Int) * (569137641917859758986206984400848948716165345186574330635105578213114738891323888352810034081320180397610472174045817706601 : Int) = (9056664924626390286453094430335846354203826807689668169800020159009663171714379918973864734705572923669944027551849 : Int) * 160019846001023331313344145016691412879330016249785454441280092278134275993849126668187295947832481 * 3556669101620183462264521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P04LogP4 * (q11EdgeS005G008082P04LogY ^ 2)) = N3.frac (9056664924626390286453094430335846354203826807689668169800020159009663171714379918973864734705572923669944027551849) (569137641917859758986206984400848948716165345186574330635105578213114738891323888352810034081320180397610472174045817706601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (569137641917859758986206984400848948716165345186574330635105578213114738891323888352810034081320180397610472174045817706601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (569137641917859758986206984400848948716165345186574330635105578213114738891323888352810034081320180397610472174045817706601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9056664924626390286453094430335846354203826807689668169800020159009663171714379918973864734705572923669944027551849 : Int) * 569137641917859758986206984400848948716165345186574330635105578213114738891323888352810034081320180397610472174045817706601 = (9056664924626390286453094430335846354203826807689668169800020159009663171714379918973864734705572923669944027551849 : Int) * 569137641917859758986206984400848948716165345186574330635105578213114738891323888352810034081320180397610472174045817706601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P04LogP4 * (q11EdgeS005G008082P04LogY ^ 2)) = q11EdgeS005G008082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P04LogY ^ 2) 4 q11EdgeS005G008082P04LogP4 q11EdgeS005G008082P04LogP5 q11EdgeS005G008082P04LogP4_exact hBridge19
theorem q11EdgeS005G008082P04LogP6_exact : (q11EdgeS005G008082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P04LogP6 := by
  have hBridge1 : q11EdgeS005G008082P04LogP6 = N3.frac (887895715232615005026306601979077798037610273078171043927669534831054111640753689984901829072168472381244747115402492663093302724962490481) (2024234265578223938107232909745194093208207856906636845715221193471034249528104705910971849428007497543791862650128548594657181917552482178229803121) := by simp only [q11EdgeS005G008082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P04LogP5 = N3.frac (9056664924626390286453094430335846354203826807689668169800020159009663171714379918973864734705572923669944027551849) (569137641917859758986206984400848948716165345186574330635105578213114738891323888352810034081320180397610472174045817706601) := by simp only [q11EdgeS005G008082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge10 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge9.trans hBridge8
  have hInt11 : (569137641917859758986206984400848948716165345186574330635105578213114738891323888352810034081320180397610472174045817706601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2024234265578223938107232909745194093208207856906636845715221193471034249528104705910971849428007497543791862650128548594657181917552482178229803121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9056664924626390286453094430335846354203826807689668169800020159009663171714379918973864734705572923669944027551849 : Int) * (98037823262986941972169 : Int) * (2024234265578223938107232909745194093208207856906636845715221193471034249528104705910971849428007497543791862650128548594657181917552482178229803121 : Int) = (887895715232615005026306601979077798037610273078171043927669534831054111640753689984901829072168472381244747115402492663093302724962490481 : Int) * 569137641917859758986206984400848948716165345186574330635105578213114738891323888352810034081320180397610472174045817706601 * 3556669101620183462264521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P04LogP5 * (q11EdgeS005G008082P04LogY ^ 2)) = N3.frac (887895715232615005026306601979077798037610273078171043927669534831054111640753689984901829072168472381244747115402492663093302724962490481) (2024234265578223938107232909745194093208207856906636845715221193471034249528104705910971849428007497543791862650128548594657181917552482178229803121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2024234265578223938107232909745194093208207856906636845715221193471034249528104705910971849428007497543791862650128548594657181917552482178229803121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2024234265578223938107232909745194093208207856906636845715221193471034249528104705910971849428007497543791862650128548594657181917552482178229803121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (887895715232615005026306601979077798037610273078171043927669534831054111640753689984901829072168472381244747115402492663093302724962490481 : Int) * 2024234265578223938107232909745194093208207856906636845715221193471034249528104705910971849428007497543791862650128548594657181917552482178229803121 = (887895715232615005026306601979077798037610273078171043927669534831054111640753689984901829072168472381244747115402492663093302724962490481 : Int) * 2024234265578223938107232909745194093208207856906636845715221193471034249528104705910971849428007497543791862650128548594657181917552482178229803121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P04LogP5 * (q11EdgeS005G008082P04LogY ^ 2)) = q11EdgeS005G008082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P04LogY ^ 2) 5 q11EdgeS005G008082P04LogP5 q11EdgeS005G008082P04LogP6 q11EdgeS005G008082P04LogP5_exact hBridge19
def q11EdgeS005G008082P04LogPositive : QI := ⟨((98404513017 : Rat) / 274877906944), ((24601128275 : Rat) / 68719476736)⟩
theorem q11EdgeS005G008082P04LogPositive_exact : logPos q11EdgeS005G008082P04LogArgument q11EdgeS005G008082P04LogK = q11EdgeS005G008082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082P04LogArgument q11EdgeS005G008082P04LogK q11EdgeS005G008082P04LogDown q11EdgeS005G008082P04LogUp q11EdgeS005G008082P04LogY q11EdgeS005G008082P04LogH0 q11EdgeS005G008082P04LogP6 q11EdgeS005G008082P04LogPositive
    q11EdgeS005G008082P04LogDown_exact q11EdgeS005G008082P04LogUp_exact q11EdgeS005G008082P04LogY_exact q11EdgeS005G008082P04LogH0_exact q11EdgeS005G008082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P04LogDown = N3.frac (786401705763) (1099511627776) := by simp only [q11EdgeS005G008082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P04LogUp = N3.frac (196600426441) (274877906944) := by simp only [q11EdgeS005G008082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P04LogY = N3.frac (-313109922013) (1885913333539) := by simp only [q11EdgeS005G008082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082P04LogH0 = N3.frac (284355324450099015387707254248244307613370949569041608294235510471242309382341230674022231806067497249893011689740085924486484) (281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495) := by simp only [q11EdgeS005G008082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P04LogP6 = N3.frac (887895715232615005026306601979077798037610273078171043927669534831054111640753689984901829072168472381244747115402492663093302724962490481) (2024234265578223938107232909745194093208207856906636845715221193471034249528104705910971849428007497543791862650128548594657181917552482178229803121) := by simp only [q11EdgeS005G008082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (786401705763 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1885913333539 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-313109922013 : Int) * 1 < (0 : Int) * 1885913333539 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G008082P04LogY) = N3.frac (313109922013) (1885913333539) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-313109922013) (1885913333539))
  have hInt18 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-313109922013 : Int) * (284355324450099015387707254248244307613370949569041608294235510471242309382341230674022231806067497249893011689740085924486484 : Int) * (531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805 : Int) = (-89034473462551814818173105336542138098993760175602373932160174641105924369930880935697544425826002204128092862768215656055882012312572292 : Int) * 1885913333539 * 281723132749340580698172457278420229614501845867354293664377261215491795751205324734640966870253489296817183726152679764767495 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogH0) = N3.frac (-89034473462551814818173105336542138098993760175602373932160174641105924369930880935697544425826002204128092862768215656055882012312572292) (531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-89034473462551814818173105336542138098993760175602373932160174641105924369930880935697544425826002204128092862768215656055882012312572292 : Int) * (531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805 : Int) = (-178068946925103629636346210673084276197987520351204747864320349282211848739861761871395088851652004408256185725536431312111764024625144584 : Int) * 1 * 531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogH0)) = N3.frac (-178068946925103629636346210673084276197987520351204747864320349282211848739861761871395088851652004408256185725536431312111764024625144584) (531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2024234265578223938107232909745194093208207856906636845715221193471034249528104705910971849428007497543791862650128548594657181917552482178229803121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3817530391660497748482860030864645711406863558614806598396076829651700263765589083593194158309961590083497866324885957927021679635038953920729255937924776175219 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (313109922013 : Int) * (887895715232615005026306601979077798037610273078171043927669534831054111640753689984901829072168472381244747115402492663093302724962490481 : Int) * (3817530391660497748482860030864645711406863558614806598396076829651700263765589083593194158309961590083497866324885957927021679635038953920729255937924776175219 : Int) = (278008958152160940377840463159096080801215917044393769016867405263787340026419383343714590848247726536088887173169581188846948699555605782856164858253 : Int) * 1885913333539 * 2024234265578223938107232909745194093208207856906636845715221193471034249528104705910971849428007497543791862650128548594657181917552482178229803121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G008082P04LogY) * q11EdgeS005G008082P04LogP6) = N3.frac (278008958152160940377840463159096080801215917044393769016867405263787340026419383343714590848247726536088887173169581188846948699555605782856164858253) (3817530391660497748482860030864645711406863558614806598396076829651700263765589083593194158309961590083497866324885957927021679635038953920729255937924776175219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1885913333539 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-313109922013 : Int) * (-313109922013 : Int) * (3556669101620183462264521 : Int) = (98037823262986941972169 : Int) * 1885913333539 * 1885913333539 := by decide +kernel
  have hBridge37 : (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) = N3.frac (98037823262986941972169) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G008082P04LogY ^ 2) = (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogY) := pow_two q11EdgeS005G008082P04LogY
  have hBridge39 : (q11EdgeS005G008082P04LogY ^ 2) = N3.frac (98037823262986941972169) (3556669101620183462264521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3556669101620183462264521 - (98037823262986941972169 : Int) * 1) * (3556669101620183462264521 : Int) = (3458631278357196520292352 : Int) * 1 * 3556669101620183462264521 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G008082P04LogY ^ 2)) = N3.frac (3458631278357196520292352) (3556669101620183462264521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3817530391660497748482860030864645711406863558614806598396076829651700263765589083593194158309961590083497866324885957927021679635038953920729255937924776175219 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3556669101620183462264521 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3712302056061832134960451363124712541162419457259573284100817653995922379631426050471235800245694580551104276405843307526126527496666068249363210244111390998528 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3458631278357196520292352 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (278008958152160940377840463159096080801215917044393769016867405263787340026419383343714590848247726536088887173169581188846948699555605782856164858253 : Int) * 3556669101620183462264521 * (3712302056061832134960451363124712541162419457259573284100817653995922379631426050471235800245694580551104276405843307526126527496666068249363210244111390998528 : Int) = (278008958152160940377840463159096080801215917044393769016867405263787340026419383343714590848247726536088887173169581188846948699555605782856164858253 : Int) * 3817530391660497748482860030864645711406863558614806598396076829651700263765589083593194158309961590083497866324885957927021679635038953920729255937924776175219 * (3458631278357196520292352 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G008082P04LogY) * q11EdgeS005G008082P04LogP6) / ((1 : Rat) - (q11EdgeS005G008082P04LogY ^ 2))) = N3.frac (278008958152160940377840463159096080801215917044393769016867405263787340026419383343714590848247726536088887173169581188846948699555605782856164858253) (3712302056061832134960451363124712541162419457259573284100817653995922379631426050471235800245694580551104276405843307526126527496666068249363210244111390998528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3712302056061832134960451363124712541162419457259573284100817653995922379631426050471235800245694580551104276405843307526126527496666068249363210244111390998528 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1856151028030916067480225681562356270581209728629786642050408826997961189815713025235617900122847290275552138202921653763063263748333034124681605122055695499264 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (278008958152160940377840463159096080801215917044393769016867405263787340026419383343714590848247726536088887173169581188846948699555605782856164858253 : Int) * (1856151028030916067480225681562356270581209728629786642050408826997961189815713025235617900122847290275552138202921653763063263748333034124681605122055695499264 : Int) = (278008958152160940377840463159096080801215917044393769016867405263787340026419383343714590848247726536088887173169581188846948699555605782856164858253 : Int) * 1 * 3712302056061832134960451363124712541162419457259573284100817653995922379631426050471235800245694580551104276405843307526126527496666068249363210244111390998528 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G008082P04LogY) * q11EdgeS005G008082P04LogP6) / ((1 : Rat) - (q11EdgeS005G008082P04LogY ^ 2)))) = N3.frac (278008958152160940377840463159096080801215917044393769016867405263787340026419383343714590848247726536088887173169581188846948699555605782856164858253) (1856151028030916067480225681562356270581209728629786642050408826997961189815713025235617900122847290275552138202921653763063263748333034124681605122055695499264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G008082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G008082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G008082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((196600426441 : Int) * 1099511627776 - (786401705763 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G008082P04LogUp - q11EdgeS005G008082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (786401705763 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (786401705763 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (786401705763 : Int) = (1 : Int) * 1099511627776 * (786401705763 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P04LogUp - q11EdgeS005G008082P04LogDown) / q11EdgeS005G008082P04LogDown) = N3.frac (1) (786401705763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1856151028030916067480225681562356270581209728629786642050408826997961189815713025235617900122847290275552138202921653763063263748333034124681605122055695499264 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (102088306541700383711412412485929594881966535074638265312772485484887865439864216387958984506756600965155367601160690956968479506158316876857488281713063252459520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-178068946925103629636346210673084276197987520351204747864320349282211848739861761871395088851652004408256185725536431312111764024625144584 : Int) * 1856151028030916067480225681562356270581209728629786642050408826997961189815713025235617900122847290275552138202921653763063263748333034124681605122055695499264 - (278008958152160940377840463159096080801215917044393769016867405263787340026419383343714590848247726536088887173169581188846948699555605782856164858253 : Int) * 531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805) * (102088306541700383711412412485929594881966535074638265312772485484887865439864216387958984506756600965155367601160690956968479506158316876857488281713063252459520 : Int) = (-34215268323028878535333590597871577623050740391159975078194747381131641758970033036486014574028736024837831327758742142689111859523308290203919025725358953282891 : Int) * 531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805 * 1856151028030916067480225681562356270581209728629786642050408826997961189815713025235617900122847290275552138202921653763063263748333034124681605122055695499264 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P04LogY) * q11EdgeS005G008082P04LogP6) / ((1 : Rat) - (q11EdgeS005G008082P04LogY ^ 2))))) = N3.frac (-34215268323028878535333590597871577623050740391159975078194747381131641758970033036486014574028736024837831327758742142689111859523308290203919025725358953282891) (102088306541700383711412412485929594881966535074638265312772485484887865439864216387958984506756600965155367601160690956968479506158316876857488281713063252459520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G008082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (102088306541700383711412412485929594881966535074638265312772485484887865439864216387958984506756600965155367601160690956968479506158316876857488281713063252459520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (9735899595422781344548455475419005859562543399299456149365662144173418563829824103160761309314403625979935417285985084244583082786399543462513759776407552000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-34215268323028878535333590597871577623050740391159975078194747381131641758970033036486014574028736024837831327758742142689111859523308290203919025725358953282891 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 102088306541700383711412412485929594881966535074638265312772485484887865439864216387958984506756600965155367601160690956968479506158316876857488281713063252459520) * (9735899595422781344548455475419005859562543399299456149365662144173418563829824103160761309314403625979935417285985084244583082786399543462513759776407552000000000000000000000 : Int) = (3485389091919914553976042128023315514703281156087573921132376248761924977669809839917275518828890664414007572306659571446932907609496190636453470156383111175377485071462470309 : Int) * 102088306541700383711412412485929594881966535074638265312772485484887865439864216387958984506756600965155367601160690956968479506158316876857488281713063252459520 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P04LogY) * q11EdgeS005G008082P04LogP6) / ((1 : Rat) - (q11EdgeS005G008082P04LogY ^ 2))))) + ((q11EdgeS005G008082P04LogK : Rat) * L2.lo)) = N3.frac (3485389091919914553976042128023315514703281156087573921132376248761924977669809839917275518828890664414007572306659571446932907609496190636453470156383111175377485071462470309) (9735899595422781344548455475419005859562543399299456149365662144173418563829824103160761309314403625979935417285985084244583082786399543462513759776407552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1856151028030916067480225681562356270581209728629786642050408826997961189815713025235617900122847290275552138202921653763063263748333034124681605122055695499264 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (11343145171300042634601379165103288320218503897182029479196942831654207271096024043106553834084066773906151955684521217440942167350924097428609809079229250273280 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-178068946925103629636346210673084276197987520351204747864320349282211848739861761871395088851652004408256185725536431312111764024625144584 : Int) * 1856151028030916067480225681562356270581209728629786642050408826997961189815713025235617900122847290275552138202921653763063263748333034124681605122055695499264 + (278008958152160940377840463159096080801215917044393769016867405263787340026419383343714590848247726536088887173169581188846948699555605782856164858253 : Int) * 531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805) * (11343145171300042634601379165103288320218503897182029479196942831654207271096024043106553834084066773906151955684521217440942167350924097428609809079229250273280 : Int) = (-3801696476938654793177320795145458519505574611447358244812381421030691908883713959286653600691125670170064600976551617071161992083349325916978043290131202097229 : Int) * 531305412418359116648540458911060558679978985036570906778950468353419107554460950647553756420593817697706951983646421590450616858720514805 * 1856151028030916067480225681562356270581209728629786642050408826997961189815713025235617900122847290275552138202921653763063263748333034124681605122055695499264 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P04LogY) * q11EdgeS005G008082P04LogP6) / ((1 : Rat) - (q11EdgeS005G008082P04LogY ^ 2))))) = N3.frac (-3801696476938654793177320795145458519505574611447358244812381421030691908883713959286653600691125670170064600976551617071161992083349325916978043290131202097229) (11343145171300042634601379165103288320218503897182029479196942831654207271096024043106553834084066773906151955684521217440942167350924097428609809079229250273280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11343145171300042634601379165103288320218503897182029479196942831654207271096024043106553834084066773906151955684521217440942167350924097428609809079229250273280 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (786401705763 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (102088306541700383711412412485929594881966535074638265312772485484887865439864216387958984506756600965155367601160690956968479506158316876857488281713063252459520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-3801696476938654793177320795145458519505574611447358244812381421030691908883713959286653600691125670170064600976551617071161992083349325916978043290131202097229 : Int) * 786401705763 + (1 : Int) * 11343145171300042634601379165103288320218503897182029479196942831654207271096024043106553834084066773906151955684521217440942167350924097428609809079229250273280) * (102088306541700383711412412485929594881966535074638265312772485484887865439864216387958984506756600965155367601160690956968479506158316876857488281713063252459520 : Int) = (-34215268292318076143294929592519534190734195005407394056711647806031389806070726651934916499905304313309587959947780560867531140053487509128430144932538539492021 : Int) * 11343145171300042634601379165103288320218503897182029479196942831654207271096024043106553834084066773906151955684521217440942167350924097428609809079229250273280 * 786401705763 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P04LogY) * q11EdgeS005G008082P04LogP6) / ((1 : Rat) - (q11EdgeS005G008082P04LogY ^ 2))))) + ((q11EdgeS005G008082P04LogUp - q11EdgeS005G008082P04LogDown) / q11EdgeS005G008082P04LogDown)) = N3.frac (-34215268292318076143294929592519534190734195005407394056711647806031389806070726651934916499905304313309587959947780560867531140053487509128430144932538539492021) (102088306541700383711412412485929594881966535074638265312772485484887865439864216387958984506756600965155367601160690956968479506158316876857488281713063252459520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G008082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (102088306541700383711412412485929594881966535074638265312772485484887865439864216387958984506756600965155367601160690956968479506158316876857488281713063252459520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (9735899595422781344548455475419005859562543399299456149365662144173418563829824103160761309314403625979935417285985084244583082786399543462513759776407552000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-34215268292318076143294929592519534190734195005407394056711647806031389806070726651934916499905304313309587959947780560867531140053487509128430144932538539492021 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 102088306541700383711412412485929594881966535074638265312772485484887865439864216387958984506756600965155367601160690956968479506158316876857488281713063252459520) * (9735899595422781344548455475419005859562543399299456149365662144173418563829824103160761309314403625979935417285985084244583082786399543462513759776407552000000000000000000000 : Int) = (3485389094848724901737267762778807135341933747624907468377885025443337695318514260964103401553966951484873427744674382274830559956200814052634782745931101084332819570984971611 : Int) * 102088306541700383711412412485929594881966535074638265312772485484887865439864216387958984506756600965155367601160690956968479506158316876857488281713063252459520 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P04LogY) * q11EdgeS005G008082P04LogP6) / ((1 : Rat) - (q11EdgeS005G008082P04LogY ^ 2))))) + ((q11EdgeS005G008082P04LogUp - q11EdgeS005G008082P04LogDown) / q11EdgeS005G008082P04LogDown)) + ((q11EdgeS005G008082P04LogK : Rat) * L2.hi)) = N3.frac (3485389094848724901737267762778807135341933747624907468377885025443337695318514260964103401553966951484873427744674382274830559956200814052634782745931101084332819570984971611) (9735899595422781344548455475419005859562543399299456149365662144173418563829824103160761309314403625979935417285985084244583082786399543462513759776407552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9735899595422781344548455475419005859562543399299456149365662144173418563829824103160761309314403625979935417285985084244583082786399543462513759776407552000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (393618052068 : Int) * 9735899595422781344548455475419005859562543399299456149365662144173418563829824103160761309314403625979935417285985084244583082786399543462513759776407552000000000000000000000 ≤ (3485389091919914553976042128023315514703281156087573921132376248761924977669809839917275518828890664414007572306659571446932907609496190636453470156383111175377485071462470309 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (3485389091919914553976042128023315514703281156087573921132376248761924977669809839917275518828890664414007572306659571446932907609496190636453470156383111175377485071462470309 : Int) * 1099511627776 < ((393618052068 : Int)+1) * 9735899595422781344548455475419005859562543399299456149365662144173418563829824103160761309314403625979935417285985084244583082786399543462513759776407552000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P04LogY) * q11EdgeS005G008082P04LogP6) / ((1 : Rat) - (q11EdgeS005G008082P04LogY ^ 2))))) + ((q11EdgeS005G008082P04LogK : Rat) * L2.lo))) = N3.frac (393618052068) 1099511627776 := root129_rdn_cert (393618052068 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9735899595422781344548455475419005859562543399299456149365662144173418563829824103160761309314403625979935417285985084244583082786399543462513759776407552000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((393618052400 : Int)-1) * 9735899595422781344548455475419005859562543399299456149365662144173418563829824103160761309314403625979935417285985084244583082786399543462513759776407552000000000000000000000 < (3485389094848724901737267762778807135341933747624907468377885025443337695318514260964103401553966951484873427744674382274830559956200814052634782745931101084332819570984971611 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (3485389094848724901737267762778807135341933747624907468377885025443337695318514260964103401553966951484873427744674382274830559956200814052634782745931101084332819570984971611 : Int) * 1099511627776 ≤ (393618052400 : Int) * 9735899595422781344548455475419005859562543399299456149365662144173418563829824103160761309314403625979935417285985084244583082786399543462513759776407552000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P04LogY) * q11EdgeS005G008082P04LogP6) / ((1 : Rat) - (q11EdgeS005G008082P04LogY ^ 2))))) + ((q11EdgeS005G008082P04LogUp - q11EdgeS005G008082P04LogDown) / q11EdgeS005G008082P04LogDown)) + ((q11EdgeS005G008082P04LogK : Rat) * L2.hi))) = N3.frac (393618052400) 1099511627776 := root129_rup_cert (393618052400 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G008082P04LogPositive.lo = N3.frac (98404513017) (274877906944) := by simp only [q11EdgeS005G008082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G008082P04LogPositive.hi = N3.frac (24601128275) (68719476736) := by simp only [q11EdgeS005G008082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (393618052068 : Int) * 274877906944 = (98404513017 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G008082P04LogY) * q11EdgeS005G008082P04LogP6) / ((1 : Rat) - (q11EdgeS005G008082P04LogY ^ 2))))) + ((q11EdgeS005G008082P04LogK : Rat) * L2.lo))) = q11EdgeS005G008082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (393618052400 : Int) * 68719476736 = (24601128275 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G008082P04LogY * q11EdgeS005G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G008082P04LogY) * q11EdgeS005G008082P04LogP6) / ((1 : Rat) - (q11EdgeS005G008082P04LogY ^ 2))))) + ((q11EdgeS005G008082P04LogUp - q11EdgeS005G008082P04LogDown) / q11EdgeS005G008082P04LogDown)) + ((q11EdgeS005G008082P04LogK : Rat) * L2.hi))) = q11EdgeS005G008082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G008082P04LogValue : QI := ⟨((98404513017 : Rat) / 274877906944), ((24601128275 : Rat) / 68719476736)⟩
theorem q11EdgeS005G008082P04LogValue_exact : logI q11EdgeS005G008082P04LogArgument = q11EdgeS005G008082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082P04LogArgument q11EdgeS005G008082P04LogK q11EdgeS005G008082P04LogPositive q11EdgeS005G008082P04LogValue q11EdgeS005G008082P04LogK_exact q11EdgeS005G008082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P04LogArgument = N3.frac (9395865612555501335664744256056096725569481) (6568439143957869066222210014274762025000000) := by simp only [q11EdgeS005G008082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6568439143957869066222210014274762025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 6568439143957869066222210014274762025000000 < (9395865612555501335664744256056096725569481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P04LogPositive.lo = N3.frac (98404513017) (274877906944) := by simp only [q11EdgeS005G008082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082P04LogPositive.hi = N3.frac (24601128275) (68719476736) := by simp only [q11EdgeS005G008082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082P04LogValue.lo = N3.frac (98404513017) (274877906944) := by simp only [q11EdgeS005G008082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082P04LogValue.hi = N3.frac (24601128275) (68719476736) := by simp only [q11EdgeS005G008082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (98404513017 : Int) * 274877906944 = (98404513017 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P04LogPositive.lo = q11EdgeS005G008082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (24601128275 : Int) * 68719476736 = (24601128275 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082P04LogPositive.hi = q11EdgeS005G008082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082P04AtanMagnitude : Rat := ((888630452287904406691 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082P04AtanReduced : Rat := ((888630452287904406691 : Rat) / 2933632821575000000000)
def q11EdgeS005G008082P04AtanRatio : Rat := ((620888987576617626764 : Rat) / 12623161738587904406691)
def q11EdgeS005G008082P04AtanDown : Rat := ((13520278745 : Rat) / 274877906944)
def q11EdgeS005G008082P04AtanUp : Rat := ((54081114981 : Rat) / 1099511627776)
def q11EdgeS005G008082P04AtanIndex : Nat := 1
theorem q11EdgeS005G008082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082P04AtanArgument = q11EdgeS005G008082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082P04AtanArgument = N3.frac (888630452287904406691) (2933632821575000000000) := by simp only [q11EdgeS005G008082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2933632821575000000000 ≤ (888630452287904406691 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G008082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P04AtanMagnitude = N3.frac (888630452287904406691) (2933632821575000000000) := by simp only [q11EdgeS005G008082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (888630452287904406691 : Int) * 2933632821575000000000 = (888630452287904406691 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P04AtanArgument = q11EdgeS005G008082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082P04AtanMagnitude = q11EdgeS005G008082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G008082P04AtanMagnitude = N3.frac (888630452287904406691) (2933632821575000000000) := by simp only [q11EdgeS005G008082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (888630452287904406691 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P04AtanReduced = N3.frac (888630452287904406691) (2933632821575000000000) := by simp only [q11EdgeS005G008082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (888630452287904406691 : Int) * 2933632821575000000000 = (888630452287904406691 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P04AtanMagnitude = q11EdgeS005G008082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P04AtanIndex_exact : atIdx q11EdgeS005G008082P04AtanReduced = q11EdgeS005G008082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G008082P04AtanReduced = N3.frac (888630452287904406691) (2933632821575000000000) := by simp only [q11EdgeS005G008082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2933632821575000000000 ≤ (888630452287904406691 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (888630452287904406691 : Int) * 8 < (3 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G008082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G008082P04AtanIndex]
theorem q11EdgeS005G008082P04AtanRatio_exact : (q11EdgeS005G008082P04AtanReduced - (q11EdgeS005G008082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082P04AtanReduced * ((q11EdgeS005G008082P04AtanIndex : Rat) / 4)) = q11EdgeS005G008082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G008082P04AtanReduced = N3.frac (888630452287904406691) (2933632821575000000000) := by simp only [q11EdgeS005G008082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G008082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G008082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G008082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((888630452287904406691 : Int) * 4 - (1 : Int) * 2933632821575000000000) * (2933632821575000000000 : Int) = (155222246894154406691 : Int) * 2933632821575000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082P04AtanReduced - ((q11EdgeS005G008082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (155222246894154406691) (2933632821575000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (888630452287904406691 : Int) * (1 : Int) * (11734531286300000000000 : Int) = (888630452287904406691 : Int) * 2933632821575000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P04AtanReduced * ((q11EdgeS005G008082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (888630452287904406691) (11734531286300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 11734531286300000000000 + (888630452287904406691 : Int) * 1) * (11734531286300000000000 : Int) = (12623161738587904406691 : Int) * 1 * 11734531286300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082P04AtanReduced * ((q11EdgeS005G008082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12623161738587904406691) (11734531286300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2933632821575000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11734531286300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12623161738587904406691 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12623161738587904406691 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (155222246894154406691 : Int) * 11734531286300000000000 * (12623161738587904406691 : Int) = (620888987576617626764 : Int) * 2933632821575000000000 * (12623161738587904406691 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082P04AtanReduced - ((q11EdgeS005G008082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P04AtanReduced * ((q11EdgeS005G008082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (620888987576617626764) (12623161738587904406691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082P04AtanRatio = N3.frac (620888987576617626764) (12623161738587904406691) := by simp only [q11EdgeS005G008082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (12623161738587904406691 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (12623161738587904406691 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (620888987576617626764 : Int) * 12623161738587904406691 = (620888987576617626764 : Int) * 12623161738587904406691 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082P04AtanReduced - ((q11EdgeS005G008082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P04AtanReduced * ((q11EdgeS005G008082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082P04AtanDown_exact : rdn q11EdgeS005G008082P04AtanRatio = q11EdgeS005G008082P04AtanDown := by
  have hBridge1 : q11EdgeS005G008082P04AtanRatio = N3.frac (620888987576617626764) (12623161738587904406691) := by simp only [q11EdgeS005G008082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12623161738587904406691 : Nat) := by decide +kernel
  have hInt3 : (54081114980 : Int) * 12623161738587904406691 ≤ (620888987576617626764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (620888987576617626764 : Int) * 1099511627776 < ((54081114980 : Int)+1) * 12623161738587904406691 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082P04AtanRatio) = N3.frac (54081114980) 1099511627776 := root129_rdn_cert (54081114980 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (54081114980 : Int) * 274877906944 = (13520278745 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082P04AtanRatio) = q11EdgeS005G008082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082P04AtanUp_exact : rup q11EdgeS005G008082P04AtanRatio = q11EdgeS005G008082P04AtanUp := by
  have hBridge1 : q11EdgeS005G008082P04AtanRatio = N3.frac (620888987576617626764) (12623161738587904406691) := by simp only [q11EdgeS005G008082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12623161738587904406691 : Nat) := by decide +kernel
  have hInt3 : ((54081114981 : Int)-1) * 12623161738587904406691 < (620888987576617626764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (620888987576617626764 : Int) * 1099511627776 ≤ (54081114981 : Int) * 12623161738587904406691 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082P04AtanRatio) = N3.frac (54081114981) 1099511627776 := root129_rup_cert (54081114981 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P04AtanUp = N3.frac (54081114981) (1099511627776) := by simp only [q11EdgeS005G008082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (54081114981 : Int) * 1099511627776 = (54081114981 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082P04AtanRatio) = q11EdgeS005G008082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082P04AtanH0 : Rat := ((1705225123059730745298314186333287111994235212486355951698289542687938354991299280857681907309701004966650568076238193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS005G008082P04AtanH1 : Rat := ((7517974992410545409779665781684881667455654130347576948129281137583420767584995489043695676031 : Rat) / (693 * 2 ^ 304))
def q11EdgeS005G008082P04AtanH2 : Rat := ((298416280848774648394011848359513692675841126491636887973019663312722133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G008082P04AtanH3 : Rat := ((564128681195760691682128753716835665695505315679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G008082P04AtanH4 : Rat := ((829491319548975068635271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G008082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P04AtanP1 : Rat := ((182797937342498775025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G008082P04AtanP2 : Rat := ((33415085896672108116499657743625563750625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G008082P04AtanP3 : Rat := ((6108208778034082516102443850726320722099743547489107078140625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G008082P04AtanP4 : Rat := ((1116567965481975223704921406035964235882792232554505914737871134684846017187890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G008082P04AtanP5 : Rat := ((204106320992815441988106127606849533756374185795154410394883941534076954710479497949243259326181640625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G008082P04AtanP6 : Rat := ((37310214476052619532067709370421141165119361874459476237008281007831759022783160788339030093974829938481009449707275390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G008082P04AtanH6_exact : hsum (-q11EdgeS005G008082P04AtanDown ^ 2) 6 0 = q11EdgeS005G008082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge8 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (-182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082P04AtanH5_exact : hsum (-q11EdgeS005G008082P04AtanDown ^ 2) 5 1 = q11EdgeS005G008082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge8 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (-182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-182797937342498775025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH6)) = q11EdgeS005G008082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P04AtanDown ^ 2) 5 0 q11EdgeS005G008082P04AtanH6 q11EdgeS005G008082P04AtanH5 q11EdgeS005G008082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0d7ef254ee6e55b5 : q11EdgeS005G008082P04AtanH4 = N3.frac (829491319548975068635271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanH4_exact : hsum (-q11EdgeS005G008082P04AtanDown ^ 2) 4 2 = q11EdgeS005G008082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge8 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (-182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P04AtanH4 = N3.frac (829491319548975068635271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0d7ef254ee6e55b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-182797937342498775025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-182797937342498775025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH5) = N3.frac (-182797937342498775025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-182797937342498775025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829491319548975068635271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH5)) = N3.frac (829491319548975068635271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829491319548975068635271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829491319548975068635271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH5)) = q11EdgeS005G008082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P04AtanDown ^ 2) 4 1 q11EdgeS005G008082P04AtanH5 q11EdgeS005G008082P04AtanH4 q11EdgeS005G008082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dc85502a84820d42 : q11EdgeS005G008082P04AtanH3 = N3.frac (564128681195760691682128753716835665695505315679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanH3_exact : hsum (-q11EdgeS005G008082P04AtanDown ^ 2) 3 3 = q11EdgeS005G008082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge8 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (-182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P04AtanH3 = N3.frac (564128681195760691682128753716835665695505315679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dc85502a84820d42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P04AtanH4 = N3.frac (829491319548975068635271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0d7ef254ee6e55b5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-182797937342498775025 : Int) * (829491319548975068635271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-151629302257060173850355740737772616008906775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH4) = N3.frac (-151629302257060173850355740737772616008906775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-151629302257060173850355740737772616008906775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564128681195760691682128753716835665695505315679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH4)) = N3.frac (564128681195760691682128753716835665695505315679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564128681195760691682128753716835665695505315679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564128681195760691682128753716835665695505315679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH4)) = q11EdgeS005G008082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P04AtanDown ^ 2) 3 2 q11EdgeS005G008082P04AtanH4 q11EdgeS005G008082P04AtanH3 q11EdgeS005G008082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f05f0e730aaf8f4a : q11EdgeS005G008082P04AtanH2 = N3.frac (298416280848774648394011848359513692675841126491636887973019663312722133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanH2_exact : hsum (-q11EdgeS005G008082P04AtanDown ^ 2) 2 4 = q11EdgeS005G008082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge8 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (-182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P04AtanH2 = N3.frac (298416280848774648394011848359513692675841126491636887973019663312722133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f05f0e730aaf8f4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P04AtanH3 = N3.frac (564128681195760691682128753716835665695505315679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_dc85502a84820d42
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-182797937342498775025 : Int) * (564128681195760691682128753716835665695505315679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-103121559318329129851202985071994446689506173098595939491433426116975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH3) = N3.frac (-103121559318329129851202985071994446689506173098595939491433426116975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-103121559318329129851202985071994446689506173098595939491433426116975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298416280848774648394011848359513692675841126491636887973019663312722133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH3)) = N3.frac (298416280848774648394011848359513692675841126491636887973019663312722133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298416280848774648394011848359513692675841126491636887973019663312722133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298416280848774648394011848359513692675841126491636887973019663312722133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH3)) = q11EdgeS005G008082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P04AtanDown ^ 2) 2 3 q11EdgeS005G008082P04AtanH3 q11EdgeS005G008082P04AtanH2 q11EdgeS005G008082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dec917deb3a504fd : q11EdgeS005G008082P04AtanH1 = N3.frac (7517974992410545409779665781684881667455654130347576948129281137583420767584995489043695676031) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanH1_exact : hsum (-q11EdgeS005G008082P04AtanDown ^ 2) 1 5 = q11EdgeS005G008082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge8 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (-182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P04AtanH1 = N3.frac (7517974992410545409779665781684881667455654130347576948129281137583420767584995489043695676031) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dec917deb3a504fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P04AtanH2 = N3.frac (298416280848774648394011848359513692675841126491636887973019663312722133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f05f0e730aaf8f4a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-182797937342498775025 : Int) * (298416280848774648394011848359513692675841126491636887973019663312722133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-10909976121715165068509482676180015790573052641723434221893963230372516340296977010141025665 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH2) = N3.frac (-10909976121715165068509482676180015790573052641723434221893963230372516340296977010141025665) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-10909976121715165068509482676180015790573052641723434221893963230372516340296977010141025665 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7517974992410545409779665781684881667455654130347576948129281137583420767584995489043695676031 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH2)) = N3.frac (7517974992410545409779665781684881667455654130347576948129281137583420767584995489043695676031) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7517974992410545409779665781684881667455654130347576948129281137583420767584995489043695676031 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7517974992410545409779665781684881667455654130347576948129281137583420767584995489043695676031 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH2)) = q11EdgeS005G008082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P04AtanDown ^ 2) 1 4 q11EdgeS005G008082P04AtanH2 q11EdgeS005G008082P04AtanH1 q11EdgeS005G008082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a0e4752b1722fd49 : q11EdgeS005G008082P04AtanH0 = N3.frac (1705225123059730745298314186333287111994235212486355951698289542687938354991299280857681907309701004966650568076238193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanH0_exact : hsum (-q11EdgeS005G008082P04AtanDown ^ 2) 0 6 = q11EdgeS005G008082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge8 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (-182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P04AtanH0 = N3.frac (1705225123059730745298314186333287111994235212486355951698289542687938354991299280857681907309701004966650568076238193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a0e4752b1722fd49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P04AtanH1 = N3.frac (7517974992410545409779665781684881667455654130347576948129281137583420767584995489043695676031) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_dec917deb3a504fd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-182797937342498775025 : Int) * (7517974992410545409779665781684881667455654130347576948129281137583420767584995489043695676031 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-1374270321605135583521738004183160938280994665678707107220915383454469236673653749198499855001903725786506753925775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH1) = N3.frac (-1374270321605135583521738004183160938280994665678707107220915383454469236673653749198499855001903725786506753925775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-1374270321605135583521738004183160938280994665678707107220915383454469236673653749198499855001903725786506753925775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1705225123059730745298314186333287111994235212486355951698289542687938354991299280857681907309701004966650568076238193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH1)) = N3.frac (1705225123059730745298314186333287111994235212486355951698289542687938354991299280857681907309701004966650568076238193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1705225123059730745298314186333287111994235212486355951698289542687938354991299280857681907309701004966650568076238193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1705225123059730745298314186333287111994235212486355951698289542687938354991299280857681907309701004966650568076238193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P04AtanDown ^ 2)) * q11EdgeS005G008082P04AtanH1)) = q11EdgeS005G008082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P04AtanDown ^ 2) 0 5 q11EdgeS005G008082P04AtanH1 q11EdgeS005G008082P04AtanH0 q11EdgeS005G008082P04AtanH1_exact hBridge33
theorem q11EdgeS005G008082P04AtanP0_exact : (q11EdgeS005G008082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G008082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe1fe5c0e476900b : q11EdgeS005G008082P04AtanP1 = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanP1_exact : (q11EdgeS005G008082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G008082P04AtanP1 = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fe1fe5c0e476900b
  have hBridge2 : q11EdgeS005G008082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge10 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (182797937342498775025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P04AtanP0 * (q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182797937342498775025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (182797937342498775025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P04AtanP0 * (q11EdgeS005G008082P04AtanDown ^ 2)) = q11EdgeS005G008082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P04AtanDown ^ 2) 0 q11EdgeS005G008082P04AtanP0 q11EdgeS005G008082P04AtanP1 q11EdgeS005G008082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ac26c1e504ebcc0a : q11EdgeS005G008082P04AtanP2 = N3.frac (33415085896672108116499657743625563750625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanP2_exact : (q11EdgeS005G008082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G008082P04AtanP2 = N3.frac (33415085896672108116499657743625563750625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ac26c1e504ebcc0a
  have hBridge2 : q11EdgeS005G008082P04AtanP1 = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fe1fe5c0e476900b
  have hBridge3 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge10 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182797937342498775025 : Int) * (182797937342498775025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (33415085896672108116499657743625563750625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P04AtanP1 * (q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (33415085896672108116499657743625563750625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33415085896672108116499657743625563750625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (33415085896672108116499657743625563750625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P04AtanP1 * (q11EdgeS005G008082P04AtanDown ^ 2)) = q11EdgeS005G008082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P04AtanDown ^ 2) 1 q11EdgeS005G008082P04AtanP1 q11EdgeS005G008082P04AtanP2 q11EdgeS005G008082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_290e6caf601f4418 : q11EdgeS005G008082P04AtanP3 = N3.frac (6108208778034082516102443850726320722099743547489107078140625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanP3_exact : (q11EdgeS005G008082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G008082P04AtanP3 = N3.frac (6108208778034082516102443850726320722099743547489107078140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_290e6caf601f4418
  have hBridge2 : q11EdgeS005G008082P04AtanP2 = N3.frac (33415085896672108116499657743625563750625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ac26c1e504ebcc0a
  have hBridge3 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge10 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33415085896672108116499657743625563750625 : Int) * (182797937342498775025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (6108208778034082516102443850726320722099743547489107078140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P04AtanP2 * (q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (6108208778034082516102443850726320722099743547489107078140625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6108208778034082516102443850726320722099743547489107078140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (6108208778034082516102443850726320722099743547489107078140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P04AtanP2 * (q11EdgeS005G008082P04AtanDown ^ 2)) = q11EdgeS005G008082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P04AtanDown ^ 2) 2 q11EdgeS005G008082P04AtanP2 q11EdgeS005G008082P04AtanP3 q11EdgeS005G008082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef5bb7d47d87cfc4 : q11EdgeS005G008082P04AtanP4 = N3.frac (1116567965481975223704921406035964235882792232554505914737871134684846017187890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanP4_exact : (q11EdgeS005G008082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G008082P04AtanP4 = N3.frac (1116567965481975223704921406035964235882792232554505914737871134684846017187890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ef5bb7d47d87cfc4
  have hBridge2 : q11EdgeS005G008082P04AtanP3 = N3.frac (6108208778034082516102443850726320722099743547489107078140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_290e6caf601f4418
  have hBridge3 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge10 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6108208778034082516102443850726320722099743547489107078140625 : Int) * (182797937342498775025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1116567965481975223704921406035964235882792232554505914737871134684846017187890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P04AtanP3 * (q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (1116567965481975223704921406035964235882792232554505914737871134684846017187890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1116567965481975223704921406035964235882792232554505914737871134684846017187890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1116567965481975223704921406035964235882792232554505914737871134684846017187890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P04AtanP3 * (q11EdgeS005G008082P04AtanDown ^ 2)) = q11EdgeS005G008082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P04AtanDown ^ 2) 3 q11EdgeS005G008082P04AtanP3 q11EdgeS005G008082P04AtanP4 q11EdgeS005G008082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da249b953396859c : q11EdgeS005G008082P04AtanP5 = N3.frac (204106320992815441988106127606849533756374185795154410394883941534076954710479497949243259326181640625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanP5_exact : (q11EdgeS005G008082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G008082P04AtanP5 = N3.frac (204106320992815441988106127606849533756374185795154410394883941534076954710479497949243259326181640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_da249b953396859c
  have hBridge2 : q11EdgeS005G008082P04AtanP4 = N3.frac (1116567965481975223704921406035964235882792232554505914737871134684846017187890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ef5bb7d47d87cfc4
  have hBridge3 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge10 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1116567965481975223704921406035964235882792232554505914737871134684846017187890625 : Int) * (182797937342498775025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (204106320992815441988106127606849533756374185795154410394883941534076954710479497949243259326181640625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P04AtanP4 * (q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (204106320992815441988106127606849533756374185795154410394883941534076954710479497949243259326181640625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204106320992815441988106127606849533756374185795154410394883941534076954710479497949243259326181640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (204106320992815441988106127606849533756374185795154410394883941534076954710479497949243259326181640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P04AtanP4 * (q11EdgeS005G008082P04AtanDown ^ 2)) = q11EdgeS005G008082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P04AtanDown ^ 2) 4 q11EdgeS005G008082P04AtanP4 q11EdgeS005G008082P04AtanP5 q11EdgeS005G008082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3d69dcbc3ee02b92 : q11EdgeS005G008082P04AtanP6 = N3.frac (37310214476052619532067709370421141165119361874459476237008281007831759022783160788339030093974829938481009449707275390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanP6_exact : (q11EdgeS005G008082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G008082P04AtanP6 = N3.frac (37310214476052619532067709370421141165119361874459476237008281007831759022783160788339030093974829938481009449707275390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3d69dcbc3ee02b92
  have hBridge2 : q11EdgeS005G008082P04AtanP5 = N3.frac (204106320992815441988106127606849533756374185795154410394883941534076954710479497949243259326181640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_da249b953396859c
  have hBridge3 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13520278745 : Int) * (13520278745 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (182797937342498775025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P04AtanDown ^ 2) = (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanDown) := pow_two q11EdgeS005G008082P04AtanDown
  have hBridge10 : (q11EdgeS005G008082P04AtanDown ^ 2) = N3.frac (182797937342498775025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204106320992815441988106127606849533756374185795154410394883941534076954710479497949243259326181640625 : Int) * (182797937342498775025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (37310214476052619532067709370421141165119361874459476237008281007831759022783160788339030093974829938481009449707275390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P04AtanP5 * (q11EdgeS005G008082P04AtanDown ^ 2)) = N3.frac (37310214476052619532067709370421141165119361874459476237008281007831759022783160788339030093974829938481009449707275390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37310214476052619532067709370421141165119361874459476237008281007831759022783160788339030093974829938481009449707275390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (37310214476052619532067709370421141165119361874459476237008281007831759022783160788339030093974829938481009449707275390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P04AtanP5 * (q11EdgeS005G008082P04AtanDown ^ 2)) = q11EdgeS005G008082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P04AtanDown ^ 2) 5 q11EdgeS005G008082P04AtanP5 q11EdgeS005G008082P04AtanP6 q11EdgeS005G008082P04AtanP5_exact hBridge19
def q11EdgeS005G008082P04AtanSeries : QI := ⟨((22645942001607337861891075243200313421495439614606741499023974476064949408556282314570868834779539873289996191339957306106794296725337652610843992880755 : Rat) / (9009 * 2 ^ 494)), ((22645942002026416325350615737949923443680112822821035838666896996545701396082181314210564687471497221536053685724498171941396038077234101999525151934861 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS005G008082P04AtanShifted : QI := ⟨((64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G008082P04AtanPositive : QI := ⟨((64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G008082P04AtanValue : QI := ⟨((323394453839 : Rat) / 1099511627776), ((323394453841 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a8f3f41b9882e491 : q11EdgeS005G008082P04AtanSeries.lo = N3.frac (22645942001607337861891075243200313421495439614606741499023974476064949408556282314570868834779539873289996191339957306106794296725337652610843992880755) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8bb9c3aa090992f7 : q11EdgeS005G008082P04AtanSeries.hi = N3.frac (22645942002026416325350615737949923443680112822821035838666896996545701396082181314210564687471497221536053685724498171941396038077234101999525151934861) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanSeries_exact : atser q11EdgeS005G008082P04AtanRatio = q11EdgeS005G008082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082P04AtanRatio q11EdgeS005G008082P04AtanDown q11EdgeS005G008082P04AtanUp q11EdgeS005G008082P04AtanH0 q11EdgeS005G008082P04AtanP6 q11EdgeS005G008082P04AtanSeries
    q11EdgeS005G008082P04AtanDown_exact q11EdgeS005G008082P04AtanUp_exact q11EdgeS005G008082P04AtanH0_exact q11EdgeS005G008082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P04AtanDown = N3.frac (13520278745) (274877906944) := by simp only [q11EdgeS005G008082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P04AtanUp = N3.frac (54081114981) (1099511627776) := by simp only [q11EdgeS005G008082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P04AtanH0 = N3.frac (1705225123059730745298314186333287111994235212486355951698289542687938354991299280857681907309701004966650568076238193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a0e4752b1722fd49
  have hBridge7 : q11EdgeS005G008082P04AtanP6 = N3.frac (37310214476052619532067709370421141165119361874459476237008281007831759022783160788339030093974829938481009449707275390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3d69dcbc3ee02b92
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (13520278745 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G008082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (13520278745 : Int) * (1705225123059730745298314186333287111994235212486355951698289542687938354991299280857681907309701004966650568076238193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (23055118986744486961079805977813911226278092905909836976250630756859503108859128326913902061370410629755745109403338780375107785 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanH0) = N3.frac (23055118986744486961079805977813911226278092905909836976250630756859503108859128326913902061370410629755745109403338780375107785) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13520278745 : Int) * (37310214476052619532067709370421141165119361874459476237008281007831759022783160788339030093974829938481009449707275390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (504444499751965543360986896901742286593407843739217814931055644099174910051697139550497632433483245782234449649021421935728759765625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanP6) = N3.frac (504444499751965543360986896901742286593407843739217814931055644099174910051697139550497632433483245782234449649021421935728759765625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (504444499751965543360986896901742286593407843739217814931055644099174910051697139550497632433483245782234449649021421935728759765625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (504444499751965543360986896901742286593407843739217814931055644099174910051697139550497632433483245782234449649021421935728759765625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanP6) / (13 : Rat)) = N3.frac (504444499751965543360986896901742286593407843739217814931055644099174910051697139550497632433483245782234449649021421935728759765625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((23055118986744486961079805977813911226278092905909836976250630756859503108859128326913902061370410629755745109403338780375107785 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (504444499751965543360986896901742286593407843739217814931055644099174910051697139550497632433483245782234449649021421935728759765625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (22645942001607337861891075243200313421495439614606741499023974476064949408556282314570868834779539873289996191339957306106794296725337652610843992880755 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanH0) - ((q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanP6) / (13 : Rat))) = N3.frac (22645942001607337861891075243200313421495439614606741499023974476064949408556282314570868834779539873289996191339957306106794296725337652610843992880755) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((23055118986744486961079805977813911226278092905909836976250630756859503108859128326913902061370410629755745109403338780375107785 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (504444499751965543360986896901742286593407843739217814931055644099174910051697139550497632433483245782234449649021421935728759765625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (22645942001607338561051151899424556519823278720421550717487245898620840902999405036027294166431775290279714744147735960283741510269028455530905028037005 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanH0) + ((q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanP6) / (13 : Rat))) = N3.frac (22645942001607338561051151899424556519823278720421550717487245898620840902999405036027294166431775290279714744147735960283741510269028455530905028037005) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((54081114981 : Int) * 274877906944 - (13520278745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G008082P04AtanUp - q11EdgeS005G008082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((22645942001607338561051151899424556519823278720421550717487245898620840902999405036027294166431775290279714744147735960283741510269028455530905028037005 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (22645942002026416325350615737949923443680112822821035838666896996545701396082181314210564687471497221536053685724498171941396038077234101999525151934861 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanH0) + ((q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P04AtanUp - q11EdgeS005G008082P04AtanDown)) = N3.frac (22645942002026416325350615737949923443680112822821035838666896996545701396082181314210564687471497221536053685724498171941396038077234101999525151934861) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G008082P04AtanSeries.lo = N3.frac (22645942001607337861891075243200313421495439614606741499023974476064949408556282314570868834779539873289996191339957306106794296725337652610843992880755) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a8f3f41b9882e491
  have hBridge52 : q11EdgeS005G008082P04AtanSeries.hi = N3.frac (22645942002026416325350615737949923443680112822821035838666896996545701396082181314210564687471497221536053685724498171941396038077234101999525151934861) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8bb9c3aa090992f7
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (22645942001607337861891075243200313421495439614606741499023974476064949408556282314570868834779539873289996191339957306106794296725337652610843992880755 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (22645942001607337861891075243200313421495439614606741499023974476064949408556282314570868834779539873289996191339957306106794296725337652610843992880755 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanH0) - ((q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanP6) / (13 : Rat))) = q11EdgeS005G008082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (22645942002026416325350615737949923443680112822821035838666896996545701396082181314210564687471497221536053685724498171941396038077234101999525151934861 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (22645942002026416325350615737949923443680112822821035838666896996545701396082181314210564687471497221536053685724498171941396038077234101999525151934861 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanH0) + ((q11EdgeS005G008082P04AtanDown * q11EdgeS005G008082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P04AtanUp - q11EdgeS005G008082P04AtanDown)) = q11EdgeS005G008082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_69b089cc6bc0e1f6 : q11EdgeS005G008082P04AtanShifted.lo = N3.frac (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b35edd1490b72221 : q11EdgeS005G008082P04AtanShifted.hi = N3.frac (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanShifted_exact : atanS q11EdgeS005G008082P04AtanReduced = q11EdgeS005G008082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082P04AtanReduced q11EdgeS005G008082P04AtanRatio q11EdgeS005G008082P04AtanIndex q11EdgeS005G008082P04AtanSeries q11EdgeS005G008082P04AtanShifted
    q11EdgeS005G008082P04AtanIndex_exact q11EdgeS005G008082P04AtanRatio_exact q11EdgeS005G008082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P04AtanSeries.lo = N3.frac (22645942001607337861891075243200313421495439614606741499023974476064949408556282314570868834779539873289996191339957306106794296725337652610843992880755) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a8f3f41b9882e491
  have hBridge9 : q11EdgeS005G008082P04AtanSeries.hi = N3.frac (22645942002026416325350615737949923443680112822821035838666896996545701396082181314210564687471497221536053685724498171941396038077234101999525151934861) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8bb9c3aa090992f7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (22645942001607337861891075243200313421495439614606741499023974476064949408556282314570868834779539873289996191339957306106794296725337652610843992880755 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G008082P04AtanSeries.lo) = N3.frac (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (22645942002026416325350615737949923443680112822821035838666896996545701396082181314210564687471497221536053685724498171941396038077234101999525151934861 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G008082P04AtanSeries.hi) = N3.frac (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G008082P04AtanShifted.lo = N3.frac (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69b089cc6bc0e1f6
  have hBridge21 : q11EdgeS005G008082P04AtanShifted.hi = N3.frac (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b35edd1490b72221
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G008082P04AtanSeries.lo) = q11EdgeS005G008082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G008082P04AtanSeries.hi) = q11EdgeS005G008082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G008082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d427f982b6ad5080 : q11EdgeS005G008082P04AtanPositive.lo = N3.frac (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8485fe8c0c1bc083 : q11EdgeS005G008082P04AtanPositive.hi = N3.frac (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G008082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P04AtanPositive_exact : atanP q11EdgeS005G008082P04AtanMagnitude = q11EdgeS005G008082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082P04AtanMagnitude q11EdgeS005G008082P04AtanReduced q11EdgeS005G008082P04AtanShifted q11EdgeS005G008082P04AtanPositive
    q11EdgeS005G008082P04AtanReduced_exact q11EdgeS005G008082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P04AtanMagnitude = N3.frac (888630452287904406691) (2933632821575000000000) := by simp only [q11EdgeS005G008082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (888630452287904406691 : Int) * 1 ≤ (1 : Int) * 2933632821575000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P04AtanShifted.lo = N3.frac (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69b089cc6bc0e1f6
  have hBridge10 : q11EdgeS005G008082P04AtanShifted.hi = N3.frac (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b35edd1490b72221
  have hBridge11 : q11EdgeS005G008082P04AtanPositive.lo = N3.frac (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d427f982b6ad5080
  have hBridge12 : q11EdgeS005G008082P04AtanPositive.hi = N3.frac (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8485fe8c0c1bc083
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G008082P04AtanShifted.lo = q11EdgeS005G008082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G008082P04AtanShifted.hi = q11EdgeS005G008082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G008082P04AtanValue_exact : atanI q11EdgeS005G008082P04AtanArgument = q11EdgeS005G008082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082P04AtanArgument q11EdgeS005G008082P04AtanMagnitude q11EdgeS005G008082P04AtanPositive q11EdgeS005G008082P04AtanValue
    q11EdgeS005G008082P04AtanMagnitude_exact q11EdgeS005G008082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P04AtanArgument = N3.frac (888630452287904406691) (2933632821575000000000) := by simp only [q11EdgeS005G008082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2933632821575000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2933632821575000000000 ≤ (888630452287904406691 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G008082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P04AtanPositive.lo = N3.frac (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d427f982b6ad5080
  have hBridge10 : q11EdgeS005G008082P04AtanPositive.hi = N3.frac (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8485fe8c0c1bc083
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (323394453839 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 159216611231514717157433161328935125322011271774382407735119070669287957750304186816626454823568350945000778088031549898456527992048622585324541853749596412719415689216 rfl
  have hInt13 : (64624512053488713305566307265968354582640592725553247815140985525669004051679069163311836880233155333106802379168747563718823655502085901156069049467242514625240434191 : Int) * 1099511627776 < ((323394453839 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 60500831657522579815354412446116712556809983438654507093710187528094651585846348118247277070955080056396728337536827177051993983691284932834584674250403587280584310783 rfl
  have hBridge14 : (rdn q11EdgeS005G008082P04AtanPositive.lo) = N3.frac (323394453839) 1099511627776 := root129_rdn_cert (323394453839 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((323394453841 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 159216978275916753659340555945290799266791838353900482034969798267530143323207999685643995982306253768227965049392838634459303001967457506335848448339279388302662172671 rfl
  have hInt17 : (64624512053688545489585921602138966304169038932623259604207974483315285089744081557556035927589289214449470019647200279867909324133965514855979620952304063365171968497 : Int) * 1099511627776 ≤ (323394453841 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 60500464613120543313447017829761038612029416859136432793859459929852466012942535249229735912217177233169541376175538441049218973772450011823278079660720611697337827328 rfl
  have hBridge18 : (rup q11EdgeS005G008082P04AtanPositive.hi) = N3.frac (323394453841) 1099511627776 := root129_rup_cert (323394453841 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G008082P04AtanValue.lo = N3.frac (323394453839) (1099511627776) := by simp only [q11EdgeS005G008082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G008082P04AtanValue.hi = N3.frac (323394453841) (1099511627776) := by simp only [q11EdgeS005G008082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (323394453839 : Int) * 1099511627776 = (323394453839 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G008082P04AtanPositive.lo) = q11EdgeS005G008082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (323394453841 : Int) * 1099511627776 = (323394453841 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G008082P04AtanPositive.hi) = q11EdgeS005G008082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G008082P04 : EV := ⟨⟨((57182002983 : Rat) / 1099511627776), ((57182003043 : Rat) / 1099511627776)⟩, ⟨((98404513017 : Rat) / 549755813888), ((24601128275 : Rat) / 137438953472)⟩, ⟨((323394453839 : Rat) / 1099511627776), ((323394453841 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G008082P04AtU_exact : edge q11EdgeS005G008082P04U q11EdgeS005G008082Y = q11EdgeS005G008082P04 := by
  refine q11Edge082_exact q11EdgeS005G008082P04U q11EdgeS005G008082Y q11EdgeS005G008082P04LogArgument q11EdgeS005G008082P04AtanArgument q11EdgeS005G008082P04LogValue q11EdgeS005G008082P04AtanValue q11EdgeS005G008082P04
    q11EdgeS005G008082P04LogArgument_exact q11EdgeS005G008082P04AtanArgument_exact q11EdgeS005G008082P04LogValue_exact q11EdgeS005G008082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P04U = N3.frac (888630452287904406691) (2562896631539764045000) := by simp only [q11EdgeS005G008082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (2562896631539764045000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 2562896631539764045000 ≤ (888630452287904406691 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G008082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082P04LogValue.lo = N3.frac (98404513017) (274877906944) := by simp only [q11EdgeS005G008082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082P04LogValue.hi = N3.frac (24601128275) (68719476736) := by simp only [q11EdgeS005G008082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (98404513017 : Int) * (549755813888 : Int) = (98404513017 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.lo) = N3.frac (98404513017) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (24601128275 : Int) * (137438953472 : Int) = (24601128275 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.hi) = N3.frac (24601128275) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082P04AtanValue.lo = N3.frac (323394453839) (1099511627776) := by simp only [q11EdgeS005G008082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082P04AtanValue.hi = N3.frac (323394453841) (1099511627776) := by simp only [q11EdgeS005G008082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((98404513017 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-451351300871 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.lo) - (1 : Rat)) = N3.frac (-451351300871) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (888630452287904406691 : Int) * (-451351300871 : Int) * (1408967323582956633194454056960000 : Int) = (-401084510633730752178476286527861 : Int) * 2562896631539764045000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.lo) - (1 : Rat))) = N3.frac (-401084510633730752178476286527861) (1408967323582956633194454056960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (323394453839 : Int) * (8806045772393478957465337856 : Int) = (2964751825304411439926328125 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082P04AtanValue.lo) = N3.frac (2964751825304411439926328125) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1408967323582956633194454056960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-401084510633730752178476286527861 : Int) * 8806045772393478957465337856 + (2964751825304411439926328125 : Int) * 1408967323582956633194454056960000) * (1408967323582956633194454056960000 : Int) = (73275781414975078209736213472139 : Int) * 1408967323582956633194454056960000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P04AtanValue.lo)) = N3.frac (73275781414975078209736213472139) (1408967323582956633194454056960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((24601128275 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-112837825197 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.hi) - (1 : Rat)) = N3.frac (-112837825197) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (352241830895739158298613514240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (888630452287904406691 : Int) * (-112837825197 : Int) * (352241830895739158298613514240000 : Int) = (-100271127639993606159645055193127 : Int) * 2562896631539764045000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.hi) - (1 : Rat))) = N3.frac (-100271127639993606159645055193127) (352241830895739158298613514240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (323394453841 : Int) * (8806045772393478957465337856 : Int) = (2964751825322746645061171875 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082P04AtanValue.hi) = N3.frac (2964751825322746645061171875) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (352241830895739158298613514240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (352241830895739158298613514240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-100271127639993606159645055193127 : Int) * 8806045772393478957465337856 + (2964751825322746645061171875 : Int) * 352241830895739158298613514240000) * (352241830895739158298613514240000 : Int) = (18318945372916259642801819806873 : Int) * 352241830895739158298613514240000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P04AtanValue.hi)) = N3.frac (18318945372916259642801819806873) (352241830895739158298613514240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1408967323582956633194454056960000 : Nat) := by decide +kernel
  have hInt79 : (57182002983 : Int) * 1408967323582956633194454056960000 ≤ (73275781414975078209736213472139 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (73275781414975078209736213472139 : Int) * 1099511627776 < ((57182002983 : Int)+1) * 1408967323582956633194454056960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P04AtanValue.lo))) = N3.frac (57182002983) 1099511627776 := root129_rdn_cert (57182002983 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (352241830895739158298613514240000 : Nat) := by decide +kernel
  have hInt83 : ((57182003043 : Int)-1) * 352241830895739158298613514240000 < (18318945372916259642801819806873 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (18318945372916259642801819806873 : Int) * 1099511627776 ≤ (57182003043 : Int) * 352241830895739158298613514240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P04AtanValue.hi))) = N3.frac (57182003043) 1099511627776 := root129_rup_cert (57182003043 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082P04.g.lo = N3.frac (57182002983) (1099511627776) := by simp only [q11EdgeS005G008082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (57182002983 : Int) * 1099511627776 = (57182002983 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P04AtanValue.lo))) = q11EdgeS005G008082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082P04.g.hi = N3.frac (57182003043) (1099511627776) := by simp only [q11EdgeS005G008082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (57182003043 : Int) * 1099511627776 = (57182003043 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P04AtanValue.hi))) = q11EdgeS005G008082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082P04.l.lo = N3.frac (98404513017) (549755813888) := by simp only [q11EdgeS005G008082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (98404513017 : Int) * 549755813888 = (98404513017 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.lo) = q11EdgeS005G008082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082P04.l.hi = N3.frac (24601128275) (137438953472) := by simp only [q11EdgeS005G008082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (24601128275 : Int) * 137438953472 = (24601128275 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P04LogValue.hi) = q11EdgeS005G008082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082P04.a.lo = N3.frac (323394453839) (1099511627776) := by simp only [q11EdgeS005G008082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (323394453839 : Int) * 1099511627776 = (323394453839 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082P04AtanValue.lo = q11EdgeS005G008082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082P04.a.hi = N3.frac (323394453841) (1099511627776) := by simp only [q11EdgeS005G008082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (323394453841 : Int) * 1099511627776 = (323394453841 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082P04AtanValue.hi = q11EdgeS005G008082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082P04_exact : edge (q11EdgeS005G008082X - pinnedEdge 4) q11EdgeS005G008082Y = q11EdgeS005G008082P04 := by
  rw [q11EdgeS005G008082P04U_exact]
  exact q11EdgeS005G008082P04AtU_exact

end Li2Lean.P0.Q11Data
end
