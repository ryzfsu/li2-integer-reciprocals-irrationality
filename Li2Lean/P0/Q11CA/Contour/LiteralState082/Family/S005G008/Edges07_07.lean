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

def q11EdgeS005G008082P07U : Rat := ((-9056973067438388773 : Rat) / 320362078942470505625)
def q11EdgeS005G008082P07LogArgument : Rat := ((134553927695864550985243830163298292445529 : Rat) / 102631861624341704159722031473043156640625)
def q11EdgeS005G008082P07AtanArgument : Rat := ((-9056973067438388773 : Rat) / 366704102696875000000)
theorem q11EdgeS005G008082P07U_exact : q11EdgeS005G008082X - pinnedEdge 7 = q11EdgeS005G008082P07U := by
  have hBridge1 : q11EdgeS005G008082X = N3.frac (2810802925942727440441) (2562896631539764045000) := by simp only [q11EdgeS005G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (320362078942470505625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2810802925942727440441 : Int) * 32 - (36 : Int) * 2562896631539764045000) * (320362078942470505625 : Int) = (-9056973067438388773 : Int) * 2562896631539764045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082X - pinnedEdge 7) = N3.frac (-9056973067438388773) (320362078942470505625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G008082P07U = N3.frac (-9056973067438388773) (320362078942470505625) := by simp only [q11EdgeS005G008082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (320362078942470505625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (320362078942470505625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-9056973067438388773 : Int) * 320362078942470505625 = (-9056973067438388773 : Int) * 320362078942470505625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G008082X - pinnedEdge 7) = q11EdgeS005G008082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G008082P07LogArgument_exact : q11EdgeS005G008082P07U ^ 2 + q11EdgeS005G008082Y ^ 2 = q11EdgeS005G008082P07LogArgument := by
  have hBridge1 : q11EdgeS005G008082P07U = N3.frac (-9056973067438388773) (320362078942470505625) := by simp only [q11EdgeS005G008082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (320362078942470505625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (320362078942470505625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (102631861624341704159722031473043156640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9056973067438388773 : Int) * (-9056973067438388773 : Int) * (102631861624341704159722031473043156640625 : Int) = (82028761144304337109064538298292445529 : Int) * 320362078942470505625 * 320362078942470505625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P07U * q11EdgeS005G008082P07U) = N3.frac (82028761144304337109064538298292445529) (102631861624341704159722031473043156640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07U ^ 2) = (q11EdgeS005G008082P07U * q11EdgeS005G008082P07U) := pow_two q11EdgeS005G008082P07U
  have hBridge8 : (q11EdgeS005G008082P07U ^ 2) = N3.frac (82028761144304337109064538298292445529) (102631861624341704159722031473043156640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (262737565758314762648888400570990481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (586726564315000000 : Int) * (586726564315000000 : Int) * (262737565758314762648888400570990481 : Int) = (344248061272883831419225000000000000 : Int) * 512579326307952809 * 512579326307952809 := by decide +kernel
  have hBridge14 : (q11EdgeS005G008082Y * q11EdgeS005G008082Y) = N3.frac (344248061272883831419225000000000000) (262737565758314762648888400570990481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G008082Y ^ 2) = (q11EdgeS005G008082Y * q11EdgeS005G008082Y) := pow_two q11EdgeS005G008082Y
  have hBridge16 : (q11EdgeS005G008082Y ^ 2) = N3.frac (344248061272883831419225000000000000) (262737565758314762648888400570990481) := hBridge15.trans hBridge14
  have hInt17 : (102631861624341704159722031473043156640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (262737565758314762648888400570990481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (102631861624341704159722031473043156640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((82028761144304337109064538298292445529 : Int) * 262737565758314762648888400570990481 + (344248061272883831419225000000000000 : Int) * 102631861624341704159722031473043156640625) * (102631861624341704159722031473043156640625 : Int) = (134553927695864550985243830163298292445529 : Int) * 102631861624341704159722031473043156640625 * 262737565758314762648888400570990481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G008082P07U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = N3.frac (134553927695864550985243830163298292445529) (102631861624341704159722031473043156640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082P07LogArgument = N3.frac (134553927695864550985243830163298292445529) (102631861624341704159722031473043156640625) := by simp only [q11EdgeS005G008082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (102631861624341704159722031473043156640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (102631861624341704159722031473043156640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (134553927695864550985243830163298292445529 : Int) * 102631861624341704159722031473043156640625 = (134553927695864550985243830163298292445529 : Int) * 102631861624341704159722031473043156640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G008082P07U ^ 2) + (q11EdgeS005G008082Y ^ 2)) = q11EdgeS005G008082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G008082P07AtanArgument_exact : q11EdgeS005G008082P07U / q11EdgeS005G008082Y = q11EdgeS005G008082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G008082P07U = N3.frac (-9056973067438388773) (320362078942470505625) := by simp only [q11EdgeS005G008082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082Y = N3.frac (586726564315000000) (512579326307952809) := by simp only [q11EdgeS005G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320362078942470505625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (586726564315000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9056973067438388773 : Int) * 512579326307952809 * (366704102696875000000 : Int) = (-9056973067438388773 : Int) * 320362078942470505625 * (586726564315000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P07U / q11EdgeS005G008082Y) = N3.frac (-9056973067438388773) (366704102696875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G008082P07AtanArgument = N3.frac (-9056973067438388773) (366704102696875000000) := by simp only [q11EdgeS005G008082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-9056973067438388773 : Int) * 366704102696875000000 = (-9056973067438388773 : Int) * 366704102696875000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P07U / q11EdgeS005G008082Y) = q11EdgeS005G008082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G008082P07LogK : Int := 0
def q11EdgeS005G008082P07LogDown : Rat := ((720748925933 : Rat) / 549755813888)
def q11EdgeS005G008082P07LogUp : Rat := ((1441497851867 : Rat) / 1099511627776)
def q11EdgeS005G008082P07LogY : Rat := ((170993112045 : Rat) / 1270504739821)
theorem q11EdgeS005G008082P07LogK_exact : logRed q11EdgeS005G008082P07LogArgument = q11EdgeS005G008082P07LogK := by
  have hBridge1 : q11EdgeS005G008082P07LogArgument = N3.frac (134553927695864550985243830163298292445529) (102631861624341704159722031473043156640625) := by simp only [q11EdgeS005G008082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (102631861624341704159722031473043156640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-22063773351038368028941206199140947132181 : Int) * 134553927695864550985243830163298292445529 + (28926371569094119430614596570430033470766 : Int) * 102631861624341704159722031473043156640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G008082P07LogArgument.num = (134553927695864550985243830163298292445529 : Int) ∧ q11EdgeS005G008082P07LogArgument.den = (102631861624341704159722031473043156640625 : Nat) := N3.canonical hInt2 (-22063773351038368028941206199140947132181) (28926371569094119430614596570430033470766) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 134553927695864550985243830163298292445529 := by decide +kernel
  have hInt6 : (134553927695864550985243830163298292445529 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 134553927695864550985243830163298292445529 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 102631861624341704159722031473043156640625 := by decide +kernel
  have hInt9 : (102631861624341704159722031473043156640625 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 102631861624341704159722031473043156640625 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (102631861624341704159722031473043156640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (102631861624341704159722031473043156640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (134553927695864550985243830163298292445529 : Int) * 1 * (102631861624341704159722031473043156640625 : Int) = (134553927695864550985243830163298292445529 : Int) * 102631861624341704159722031473043156640625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P07LogArgument / pow2z (0 : Int)) = N3.frac (134553927695864550985243830163298292445529) (102631861624341704159722031473043156640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (102631861624341704159722031473043156640625 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (134553927695864550985243830163298292445529 : Int) * 3 ≤ (4 : Int) * 102631861624341704159722031473043156640625 := by decide +kernel
  have hBridge42 : (q11EdgeS005G008082P07LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (102631861624341704159722031473043156640625 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 102631861624341704159722031473043156640625 ≤ (134553927695864550985243830163298292445529 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G008082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G008082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G008082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 134553927695864550985243830163298292445529 : Int) - (Nat.log2 102631861624341704159722031473043156640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G008082P07LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G008082P07LogDown_exact : rdn (q11EdgeS005G008082P07LogArgument / pow2z q11EdgeS005G008082P07LogK) = q11EdgeS005G008082P07LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G008082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P07LogArgument = N3.frac (134553927695864550985243830163298292445529) (102631861624341704159722031473043156640625) := by simp only [q11EdgeS005G008082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (102631861624341704159722031473043156640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (102631861624341704159722031473043156640625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (134553927695864550985243830163298292445529 : Int) * 1 * (102631861624341704159722031473043156640625 : Int) = (134553927695864550985243830163298292445529 : Int) * 102631861624341704159722031473043156640625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P07LogArgument / pow2z q11EdgeS005G008082P07LogK) = N3.frac (134553927695864550985243830163298292445529) (102631861624341704159722031473043156640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102631861624341704159722031473043156640625 : Nat) := by decide +kernel
  have hInt17 : (1441497851866 : Int) * 102631861624341704159722031473043156640625 ≤ (134553927695864550985243830163298292445529 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (134553927695864550985243830163298292445529 : Int) * 1099511627776 < ((1441497851866 : Int)+1) * 102631861624341704159722031473043156640625 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G008082P07LogArgument / pow2z q11EdgeS005G008082P07LogK)) = N3.frac (1441497851866) 1099511627776 := root129_rdn_cert (1441497851866 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P07LogDown = N3.frac (720748925933) (549755813888) := by simp only [q11EdgeS005G008082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1441497851866 : Int) * 549755813888 = (720748925933 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G008082P07LogArgument / pow2z q11EdgeS005G008082P07LogK)) = q11EdgeS005G008082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P07LogUp_exact : rup (q11EdgeS005G008082P07LogArgument / pow2z q11EdgeS005G008082P07LogK) = q11EdgeS005G008082P07LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G008082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G008082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G008082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P07LogArgument = N3.frac (134553927695864550985243830163298292445529) (102631861624341704159722031473043156640625) := by simp only [q11EdgeS005G008082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (102631861624341704159722031473043156640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (102631861624341704159722031473043156640625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (134553927695864550985243830163298292445529 : Int) * 1 * (102631861624341704159722031473043156640625 : Int) = (134553927695864550985243830163298292445529 : Int) * 102631861624341704159722031473043156640625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P07LogArgument / pow2z q11EdgeS005G008082P07LogK) = N3.frac (134553927695864550985243830163298292445529) (102631861624341704159722031473043156640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102631861624341704159722031473043156640625 : Nat) := by decide +kernel
  have hInt17 : ((1441497851867 : Int)-1) * 102631861624341704159722031473043156640625 < (134553927695864550985243830163298292445529 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (134553927695864550985243830163298292445529 : Int) * 1099511627776 ≤ (1441497851867 : Int) * 102631861624341704159722031473043156640625 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G008082P07LogArgument / pow2z q11EdgeS005G008082P07LogK)) = N3.frac (1441497851867) 1099511627776 := root129_rup_cert (1441497851867 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G008082P07LogUp = N3.frac (1441497851867) (1099511627776) := by simp only [q11EdgeS005G008082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1441497851867 : Int) * 1099511627776 = (1441497851867 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G008082P07LogArgument / pow2z q11EdgeS005G008082P07LogK)) = q11EdgeS005G008082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G008082P07LogY_exact : logCoordinate q11EdgeS005G008082P07LogDown = q11EdgeS005G008082P07LogY := by
  have hBridge1 : q11EdgeS005G008082P07LogDown = N3.frac (720748925933) (549755813888) := by simp only [q11EdgeS005G008082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((720748925933 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (170993112045 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G008082P07LogDown - (1 : Rat)) = N3.frac (170993112045) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((720748925933 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1270504739821 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G008082P07LogDown + (1 : Rat)) = N3.frac (1270504739821) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (170993112045 : Int) * 549755813888 * (1270504739821 : Int) = (170993112045 : Int) * 549755813888 * (1270504739821 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G008082P07LogDown - (1 : Rat)) / (q11EdgeS005G008082P07LogDown + (1 : Rat))) = N3.frac (170993112045) (1270504739821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G008082P07LogDown = ((q11EdgeS005G008082P07LogDown - (1 : Rat)) / (q11EdgeS005G008082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G008082P07LogDown = N3.frac (170993112045) (1270504739821) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (170993112045 : Int) * 1270504739821 = (170993112045 : Int) * 1270504739821 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G008082P07LogDown = q11EdgeS005G008082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G008082P07LogH0 : Rat := ((121282630098527802569153172066027648067476531763324201219397225676851064274202897783212259233694191464537378783189774665636 : Rat) / 120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211)
def q11EdgeS005G008082P07LogH1 : Rat := ((75502057966134504670719620828546836921323070520013916917117292309362491015252989806496836469790411 : Rat) / 224039325569781480329421075344258984389187028570770696738115890610930829332368554929647590409314113)
def q11EdgeS005G008082P07LogH2 : Rat := ((46871916374941963398046373494568713155963606328795922727651177208576228256 : Rat) / 231323858128630855684784029538201960270531060836586478290925186961823670655)
def q11EdgeS005G008082P07LogH3 : Rat := ((29071205841071311277257573330826410808192641697191 : Rat) / 200630004803296406887129577137124080073176137297437)
def q11EdgeS005G008082P07LogH4 : Rat := ((18019153032285401250970676 : Rat) / 159804047096855063408092059)
def q11EdgeS005G008082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P07LogP1 : Rat := ((29238644366833924082025 : Rat) / 1614182293907626903112041)
def q11EdgeS005G008082P07LogP2 : Rat := ((854898324410189161281839405616881238928100625 : Rat) / 2605584477964888401131552949832780260690599185681)
def q11EdgeS005G008082P07LogP3 : Rat := ((24996068077231737893915996721035375989708738534253889758679953765625 : Rat) / 4205888329611470103359709627967308368555110197028845059835003399305884921)
def q11EdgeS005G008082P07LogP4 : Rat := ((730851145079349029173875547031154774266241417855298177435511148801724619938518270125390625 : Rat) / 6789070471811560009982456828613908617854152380932445355700481533664570585829350149383260315433761)
def q11EdgeS005G008082P07LogP5 : Rat := ((21369096716068431485059522132526040676743191875376337326256890356142297413249979867608889571558476108597666015625 : Rat) / 10958797347689318808160314309576772395224764536907649889010592620538046801201075823985864587376993760820970467073697016201)
def q11EdgeS005G008082P07LogP6 : Rat := ((624803419321603550273743418768094694078196103221590195545418181386505237975794938296295106495909865579886249345973777060887617431640625 : Rat) / 17689496641161962183879948513496002497355851615943709608555411206759631194892305147269259731285527771902241665844867170039293776569258542895176241)
theorem q11EdgeS005G008082P07LogH6_exact : hsum (q11EdgeS005G008082P07LogY ^ 2) 6 0 = q11EdgeS005G008082P07LogH6 := by
  have hBridge1 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge8 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G008082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G008082P07LogH5_exact : hsum (q11EdgeS005G008082P07LogY ^ 2) 5 1 = q11EdgeS005G008082P07LogH5 := by
  have hBridge1 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge8 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29238644366833924082025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1614182293907626903112041 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH6)) = q11EdgeS005G008082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P07LogY ^ 2) 5 0 q11EdgeS005G008082P07LogH6 q11EdgeS005G008082P07LogH5 q11EdgeS005G008082P07LogH6_exact hBridge32
theorem q11EdgeS005G008082P07LogH4_exact : hsum (q11EdgeS005G008082P07LogY ^ 2) 4 2 = q11EdgeS005G008082P07LogH4 := by
  have hBridge1 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge8 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P07LogH4 = N3.frac (18019153032285401250970676) (159804047096855063408092059) := by simp only [q11EdgeS005G008082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17756005232983895934232451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29238644366833924082025 : Int) * (1 : Int) * (17756005232983895934232451 : Int) = (29238644366833924082025 : Int) * 1614182293907626903112041 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH5) = N3.frac (29238644366833924082025) (17756005232983895934232451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17756005232983895934232451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (159804047096855063408092059 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17756005232983895934232451 + (29238644366833924082025 : Int) * 9) * (159804047096855063408092059 : Int) = (18019153032285401250970676 : Int) * 9 * 17756005232983895934232451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH5)) = N3.frac (18019153032285401250970676) (159804047096855063408092059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159804047096855063408092059 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (159804047096855063408092059 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18019153032285401250970676 : Int) * 159804047096855063408092059 = (18019153032285401250970676 : Int) * 159804047096855063408092059 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH5)) = q11EdgeS005G008082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P07LogY ^ 2) 4 1 q11EdgeS005G008082P07LogH5 q11EdgeS005G008082P07LogH4 q11EdgeS005G008082P07LogH5_exact hBridge32
theorem q11EdgeS005G008082P07LogH3_exact : hsum (q11EdgeS005G008082P07LogY ^ 2) 3 3 = q11EdgeS005G008082P07LogH3 := by
  have hBridge1 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge8 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P07LogH3 = N3.frac (29071205841071311277257573330826410808192641697191) (200630004803296406887129577137124080073176137297437) := by simp only [q11EdgeS005G008082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P07LogH4 = N3.frac (18019153032285401250970676) (159804047096855063408092059) := by simp only [q11EdgeS005G008082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (159804047096855063408092059 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28661429257613772412447082448160582867596591042491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29238644366833924082025 : Int) * (18019153032285401250970676 : Int) * (28661429257613772412447082448160582867596591042491 : Int) = (58539511922505552115784411809403991513721522100 : Int) * 1614182293907626903112041 * 159804047096855063408092059 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH4) = N3.frac (58539511922505552115784411809403991513721522100) (28661429257613772412447082448160582867596591042491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28661429257613772412447082448160582867596591042491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (200630004803296406887129577137124080073176137297437 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 28661429257613772412447082448160582867596591042491 + (58539511922505552115784411809403991513721522100 : Int) * 7) * (200630004803296406887129577137124080073176137297437 : Int) = (29071205841071311277257573330826410808192641697191 : Int) * 7 * 28661429257613772412447082448160582867596591042491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH4)) = N3.frac (29071205841071311277257573330826410808192641697191) (200630004803296406887129577137124080073176137297437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (200630004803296406887129577137124080073176137297437 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (200630004803296406887129577137124080073176137297437 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29071205841071311277257573330826410808192641697191 : Int) * 200630004803296406887129577137124080073176137297437 = (29071205841071311277257573330826410808192641697191 : Int) * 200630004803296406887129577137124080073176137297437 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH4)) = q11EdgeS005G008082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P07LogY ^ 2) 3 2 q11EdgeS005G008082P07LogH4 q11EdgeS005G008082P07LogH3 q11EdgeS005G008082P07LogH4_exact hBridge32
theorem q11EdgeS005G008082P07LogH2_exact : hsum (q11EdgeS005G008082P07LogY ^ 2) 2 4 = q11EdgeS005G008082P07LogH2 := by
  have hBridge1 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge8 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P07LogH2 = N3.frac (46871916374941963398046373494568713155963606328795922727651177208576228256) (231323858128630855684784029538201960270531060836586478290925186961823670655) := by simp only [q11EdgeS005G008082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P07LogH3 = N3.frac (29071205841071311277257573330826410808192641697191) (200630004803296406887129577137124080073176137297437) := by simp only [q11EdgeS005G008082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (200630004803296406887129577137124080073176137297437 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46264771625726171136956805907640392054106212167317295658185037392364734131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29238644366833924082025 : Int) * (29071205841071311277257573330826410808192641697191 : Int) * (46264771625726171136956805907640392054106212167317295658185037392364734131 : Int) = (121428949843158452217913517385664220371478832295725413893227963242298825 : Int) * 1614182293907626903112041 * 200630004803296406887129577137124080073176137297437 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH3) = N3.frac (121428949843158452217913517385664220371478832295725413893227963242298825) (46264771625726171136956805907640392054106212167317295658185037392364734131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46264771625726171136956805907640392054106212167317295658185037392364734131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (231323858128630855684784029538201960270531060836586478290925186961823670655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46264771625726171136956805907640392054106212167317295658185037392364734131 + (121428949843158452217913517385664220371478832295725413893227963242298825 : Int) * 5) * (231323858128630855684784029538201960270531060836586478290925186961823670655 : Int) = (46871916374941963398046373494568713155963606328795922727651177208576228256 : Int) * 5 * 46264771625726171136956805907640392054106212167317295658185037392364734131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH3)) = N3.frac (46871916374941963398046373494568713155963606328795922727651177208576228256) (231323858128630855684784029538201960270531060836586478290925186961823670655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231323858128630855684784029538201960270531060836586478290925186961823670655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (231323858128630855684784029538201960270531060836586478290925186961823670655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46871916374941963398046373494568713155963606328795922727651177208576228256 : Int) * 231323858128630855684784029538201960270531060836586478290925186961823670655 = (46871916374941963398046373494568713155963606328795922727651177208576228256 : Int) * 231323858128630855684784029538201960270531060836586478290925186961823670655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH3)) = q11EdgeS005G008082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P07LogY ^ 2) 2 3 q11EdgeS005G008082P07LogH3 q11EdgeS005G008082P07LogH2 q11EdgeS005G008082P07LogH3_exact hBridge32
theorem q11EdgeS005G008082P07LogH1_exact : hsum (q11EdgeS005G008082P07LogY ^ 2) 1 5 = q11EdgeS005G008082P07LogH1 := by
  have hBridge1 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge8 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P07LogH1 = N3.frac (75502057966134504670719620828546836921323070520013916917117292309362491015252989806496836469790411) (224039325569781480329421075344258984389187028570770696738115890610930829332368554929647590409314113) := by simp only [q11EdgeS005G008082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P07LogH2 = N3.frac (46871916374941963398046373494568713155963606328795922727651177208576228256) (231323858128630855684784029538201960270531060836586478290925186961823670655) := by simp only [q11EdgeS005G008082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (231323858128630855684784029538201960270531060836586478290925186961823670655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (74679775189927160109807025114752994796395676190256898912705296870310276444122851643215863469771371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29238644366833924082025 : Int) * (46871916374941963398046373494568713155963606328795922727651177208576228256 : Int) * (74679775189927160109807025114752994796395676190256898912705296870310276444122851643215863469771371 : Int) = (274094258735781520304198571264614041642464776585672668137331813017404857043379387760324333339680 : Int) * 1614182293907626903112041 * 231323858128630855684784029538201960270531060836586478290925186961823670655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH2) = N3.frac (274094258735781520304198571264614041642464776585672668137331813017404857043379387760324333339680) (74679775189927160109807025114752994796395676190256898912705296870310276444122851643215863469771371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (74679775189927160109807025114752994796395676190256898912705296870310276444122851643215863469771371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (224039325569781480329421075344258984389187028570770696738115890610930829332368554929647590409314113 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 74679775189927160109807025114752994796395676190256898912705296870310276444122851643215863469771371 + (274094258735781520304198571264614041642464776585672668137331813017404857043379387760324333339680 : Int) * 3) * (224039325569781480329421075344258984389187028570770696738115890610930829332368554929647590409314113 : Int) = (75502057966134504670719620828546836921323070520013916917117292309362491015252989806496836469790411 : Int) * 3 * 74679775189927160109807025114752994796395676190256898912705296870310276444122851643215863469771371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH2)) = N3.frac (75502057966134504670719620828546836921323070520013916917117292309362491015252989806496836469790411) (224039325569781480329421075344258984389187028570770696738115890610930829332368554929647590409314113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (224039325569781480329421075344258984389187028570770696738115890610930829332368554929647590409314113 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (224039325569781480329421075344258984389187028570770696738115890610930829332368554929647590409314113 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (75502057966134504670719620828546836921323070520013916917117292309362491015252989806496836469790411 : Int) * 224039325569781480329421075344258984389187028570770696738115890610930829332368554929647590409314113 = (75502057966134504670719620828546836921323070520013916917117292309362491015252989806496836469790411 : Int) * 224039325569781480329421075344258984389187028570770696738115890610930829332368554929647590409314113 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH2)) = q11EdgeS005G008082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P07LogY ^ 2) 1 4 q11EdgeS005G008082P07LogH2 q11EdgeS005G008082P07LogH1 q11EdgeS005G008082P07LogH2_exact hBridge32
theorem q11EdgeS005G008082P07LogH0_exact : hsum (q11EdgeS005G008082P07LogY ^ 2) 0 6 = q11EdgeS005G008082P07LogH0 := by
  have hBridge1 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge6 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge8 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G008082P07LogH0 = N3.frac (121282630098527802569153172066027648067476531763324201219397225676851064274202897783212259233694191464537378783189774665636) (120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211) := by simp only [q11EdgeS005G008082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G008082P07LogH1 = N3.frac (75502057966134504670719620828546836921323070520013916917117292309362491015252989806496836469790411) (224039325569781480329421075344258984389187028570770696738115890610930829332368554929647590409314113) := by simp only [q11EdgeS005G008082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (224039325569781480329421075344258984389187028570770696738115890610930829332368554929647590409314113 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29238644366833924082025 : Int) * (75502057966134504670719620828546836921323070520013916917117292309362491015252989806496836469790411 : Int) * (120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 : Int) = (735859273945295679389714660683151720004121857340052440280706850932549460991063719367748772547260095506703645379107487425 : Int) * 1614182293907626903112041 * 224039325569781480329421075344258984389187028570770696738115890610930829332368554929647590409314113 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH1) = N3.frac (735859273945295679389714660683151720004121857340052440280706850932549460991063719367748772547260095506703645379107487425) (120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 + (735859273945295679389714660683151720004121857340052440280706850932549460991063719367748772547260095506703645379107487425 : Int) * 1) * (120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 : Int) = (121282630098527802569153172066027648067476531763324201219397225676851064274202897783212259233694191464537378783189774665636 : Int) * 1 * 120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH1)) = N3.frac (121282630098527802569153172066027648067476531763324201219397225676851064274202897783212259233694191464537378783189774665636) (120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (121282630098527802569153172066027648067476531763324201219397225676851064274202897783212259233694191464537378783189774665636 : Int) * 120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 = (121282630098527802569153172066027648067476531763324201219397225676851064274202897783212259233694191464537378783189774665636 : Int) * 120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G008082P07LogY ^ 2) * q11EdgeS005G008082P07LogH1)) = q11EdgeS005G008082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G008082P07LogY ^ 2) 0 5 q11EdgeS005G008082P07LogH1 q11EdgeS005G008082P07LogH0 q11EdgeS005G008082P07LogH1_exact hBridge32
theorem q11EdgeS005G008082P07LogP0_exact : (q11EdgeS005G008082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P07LogP0 := by
  have hBridge1 : q11EdgeS005G008082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G008082P07LogP1_exact : (q11EdgeS005G008082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P07LogP1 := by
  have hBridge1 : q11EdgeS005G008082P07LogP1 = N3.frac (29238644366833924082025) (1614182293907626903112041) := by simp only [q11EdgeS005G008082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge10 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (29238644366833924082025 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1 * 1614182293907626903112041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P07LogP0 * (q11EdgeS005G008082P07LogY ^ 2)) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29238644366833924082025 : Int) * 1614182293907626903112041 = (29238644366833924082025 : Int) * 1614182293907626903112041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P07LogP0 * (q11EdgeS005G008082P07LogY ^ 2)) = q11EdgeS005G008082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P07LogY ^ 2) 0 q11EdgeS005G008082P07LogP0 q11EdgeS005G008082P07LogP1 q11EdgeS005G008082P07LogP0_exact hBridge19
theorem q11EdgeS005G008082P07LogP2_exact : (q11EdgeS005G008082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P07LogP2 := by
  have hBridge1 : q11EdgeS005G008082P07LogP2 = N3.frac (854898324410189161281839405616881238928100625) (2605584477964888401131552949832780260690599185681) := by simp only [q11EdgeS005G008082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P07LogP1 = N3.frac (29238644366833924082025) (1614182293907626903112041) := by simp only [q11EdgeS005G008082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge10 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge9.trans hBridge8
  have hInt11 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2605584477964888401131552949832780260690599185681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29238644366833924082025 : Int) * (29238644366833924082025 : Int) * (2605584477964888401131552949832780260690599185681 : Int) = (854898324410189161281839405616881238928100625 : Int) * 1614182293907626903112041 * 1614182293907626903112041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P07LogP1 * (q11EdgeS005G008082P07LogY ^ 2)) = N3.frac (854898324410189161281839405616881238928100625) (2605584477964888401131552949832780260690599185681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2605584477964888401131552949832780260690599185681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2605584477964888401131552949832780260690599185681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (854898324410189161281839405616881238928100625 : Int) * 2605584477964888401131552949832780260690599185681 = (854898324410189161281839405616881238928100625 : Int) * 2605584477964888401131552949832780260690599185681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P07LogP1 * (q11EdgeS005G008082P07LogY ^ 2)) = q11EdgeS005G008082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P07LogY ^ 2) 1 q11EdgeS005G008082P07LogP1 q11EdgeS005G008082P07LogP2 q11EdgeS005G008082P07LogP1_exact hBridge19
theorem q11EdgeS005G008082P07LogP3_exact : (q11EdgeS005G008082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P07LogP3 := by
  have hBridge1 : q11EdgeS005G008082P07LogP3 = N3.frac (24996068077231737893915996721035375989708738534253889758679953765625) (4205888329611470103359709627967308368555110197028845059835003399305884921) := by simp only [q11EdgeS005G008082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P07LogP2 = N3.frac (854898324410189161281839405616881238928100625) (2605584477964888401131552949832780260690599185681) := by simp only [q11EdgeS005G008082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge10 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge9.trans hBridge8
  have hInt11 : (2605584477964888401131552949832780260690599185681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4205888329611470103359709627967308368555110197028845059835003399305884921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (854898324410189161281839405616881238928100625 : Int) * (29238644366833924082025 : Int) * (4205888329611470103359709627967308368555110197028845059835003399305884921 : Int) = (24996068077231737893915996721035375989708738534253889758679953765625 : Int) * 2605584477964888401131552949832780260690599185681 * 1614182293907626903112041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P07LogP2 * (q11EdgeS005G008082P07LogY ^ 2)) = N3.frac (24996068077231737893915996721035375989708738534253889758679953765625) (4205888329611470103359709627967308368555110197028845059835003399305884921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4205888329611470103359709627967308368555110197028845059835003399305884921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4205888329611470103359709627967308368555110197028845059835003399305884921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24996068077231737893915996721035375989708738534253889758679953765625 : Int) * 4205888329611470103359709627967308368555110197028845059835003399305884921 = (24996068077231737893915996721035375989708738534253889758679953765625 : Int) * 4205888329611470103359709627967308368555110197028845059835003399305884921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P07LogP2 * (q11EdgeS005G008082P07LogY ^ 2)) = q11EdgeS005G008082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P07LogY ^ 2) 2 q11EdgeS005G008082P07LogP2 q11EdgeS005G008082P07LogP3 q11EdgeS005G008082P07LogP2_exact hBridge19
theorem q11EdgeS005G008082P07LogP4_exact : (q11EdgeS005G008082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P07LogP4 := by
  have hBridge1 : q11EdgeS005G008082P07LogP4 = N3.frac (730851145079349029173875547031154774266241417855298177435511148801724619938518270125390625) (6789070471811560009982456828613908617854152380932445355700481533664570585829350149383260315433761) := by simp only [q11EdgeS005G008082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P07LogP3 = N3.frac (24996068077231737893915996721035375989708738534253889758679953765625) (4205888329611470103359709627967308368555110197028845059835003399305884921) := by simp only [q11EdgeS005G008082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge10 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge9.trans hBridge8
  have hInt11 : (4205888329611470103359709627967308368555110197028845059835003399305884921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6789070471811560009982456828613908617854152380932445355700481533664570585829350149383260315433761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24996068077231737893915996721035375989708738534253889758679953765625 : Int) * (29238644366833924082025 : Int) * (6789070471811560009982456828613908617854152380932445355700481533664570585829350149383260315433761 : Int) = (730851145079349029173875547031154774266241417855298177435511148801724619938518270125390625 : Int) * 4205888329611470103359709627967308368555110197028845059835003399305884921 * 1614182293907626903112041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P07LogP3 * (q11EdgeS005G008082P07LogY ^ 2)) = N3.frac (730851145079349029173875547031154774266241417855298177435511148801724619938518270125390625) (6789070471811560009982456828613908617854152380932445355700481533664570585829350149383260315433761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6789070471811560009982456828613908617854152380932445355700481533664570585829350149383260315433761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6789070471811560009982456828613908617854152380932445355700481533664570585829350149383260315433761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (730851145079349029173875547031154774266241417855298177435511148801724619938518270125390625 : Int) * 6789070471811560009982456828613908617854152380932445355700481533664570585829350149383260315433761 = (730851145079349029173875547031154774266241417855298177435511148801724619938518270125390625 : Int) * 6789070471811560009982456828613908617854152380932445355700481533664570585829350149383260315433761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P07LogP3 * (q11EdgeS005G008082P07LogY ^ 2)) = q11EdgeS005G008082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P07LogY ^ 2) 3 q11EdgeS005G008082P07LogP3 q11EdgeS005G008082P07LogP4 q11EdgeS005G008082P07LogP3_exact hBridge19
theorem q11EdgeS005G008082P07LogP5_exact : (q11EdgeS005G008082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P07LogP5 := by
  have hBridge1 : q11EdgeS005G008082P07LogP5 = N3.frac (21369096716068431485059522132526040676743191875376337326256890356142297413249979867608889571558476108597666015625) (10958797347689318808160314309576772395224764536907649889010592620538046801201075823985864587376993760820970467073697016201) := by simp only [q11EdgeS005G008082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P07LogP4 = N3.frac (730851145079349029173875547031154774266241417855298177435511148801724619938518270125390625) (6789070471811560009982456828613908617854152380932445355700481533664570585829350149383260315433761) := by simp only [q11EdgeS005G008082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge10 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge9.trans hBridge8
  have hInt11 : (6789070471811560009982456828613908617854152380932445355700481533664570585829350149383260315433761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10958797347689318808160314309576772395224764536907649889010592620538046801201075823985864587376993760820970467073697016201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (730851145079349029173875547031154774266241417855298177435511148801724619938518270125390625 : Int) * (29238644366833924082025 : Int) * (10958797347689318808160314309576772395224764536907649889010592620538046801201075823985864587376993760820970467073697016201 : Int) = (21369096716068431485059522132526040676743191875376337326256890356142297413249979867608889571558476108597666015625 : Int) * 6789070471811560009982456828613908617854152380932445355700481533664570585829350149383260315433761 * 1614182293907626903112041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P07LogP4 * (q11EdgeS005G008082P07LogY ^ 2)) = N3.frac (21369096716068431485059522132526040676743191875376337326256890356142297413249979867608889571558476108597666015625) (10958797347689318808160314309576772395224764536907649889010592620538046801201075823985864587376993760820970467073697016201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10958797347689318808160314309576772395224764536907649889010592620538046801201075823985864587376993760820970467073697016201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10958797347689318808160314309576772395224764536907649889010592620538046801201075823985864587376993760820970467073697016201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21369096716068431485059522132526040676743191875376337326256890356142297413249979867608889571558476108597666015625 : Int) * 10958797347689318808160314309576772395224764536907649889010592620538046801201075823985864587376993760820970467073697016201 = (21369096716068431485059522132526040676743191875376337326256890356142297413249979867608889571558476108597666015625 : Int) * 10958797347689318808160314309576772395224764536907649889010592620538046801201075823985864587376993760820970467073697016201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P07LogP4 * (q11EdgeS005G008082P07LogY ^ 2)) = q11EdgeS005G008082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P07LogY ^ 2) 4 q11EdgeS005G008082P07LogP4 q11EdgeS005G008082P07LogP5 q11EdgeS005G008082P07LogP4_exact hBridge19
theorem q11EdgeS005G008082P07LogP6_exact : (q11EdgeS005G008082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P07LogP6 := by
  have hBridge1 : q11EdgeS005G008082P07LogP6 = N3.frac (624803419321603550273743418768094694078196103221590195545418181386505237975794938296295106495909865579886249345973777060887617431640625) (17689496641161962183879948513496002497355851615943709608555411206759631194892305147269259731285527771902241665844867170039293776569258542895176241) := by simp only [q11EdgeS005G008082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082P07LogP5 = N3.frac (21369096716068431485059522132526040676743191875376337326256890356142297413249979867608889571558476108597666015625) (10958797347689318808160314309576772395224764536907649889010592620538046801201075823985864587376993760820970467073697016201) := by simp only [q11EdgeS005G008082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge8 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge10 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge9.trans hBridge8
  have hInt11 : (10958797347689318808160314309576772395224764536907649889010592620538046801201075823985864587376993760820970467073697016201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17689496641161962183879948513496002497355851615943709608555411206759631194892305147269259731285527771902241665844867170039293776569258542895176241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21369096716068431485059522132526040676743191875376337326256890356142297413249979867608889571558476108597666015625 : Int) * (29238644366833924082025 : Int) * (17689496641161962183879948513496002497355851615943709608555411206759631194892305147269259731285527771902241665844867170039293776569258542895176241 : Int) = (624803419321603550273743418768094694078196103221590195545418181386505237975794938296295106495909865579886249345973777060887617431640625 : Int) * 10958797347689318808160314309576772395224764536907649889010592620538046801201075823985864587376993760820970467073697016201 * 1614182293907626903112041 := by decide +kernel
  have hBridge15 : (q11EdgeS005G008082P07LogP5 * (q11EdgeS005G008082P07LogY ^ 2)) = N3.frac (624803419321603550273743418768094694078196103221590195545418181386505237975794938296295106495909865579886249345973777060887617431640625) (17689496641161962183879948513496002497355851615943709608555411206759631194892305147269259731285527771902241665844867170039293776569258542895176241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17689496641161962183879948513496002497355851615943709608555411206759631194892305147269259731285527771902241665844867170039293776569258542895176241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17689496641161962183879948513496002497355851615943709608555411206759631194892305147269259731285527771902241665844867170039293776569258542895176241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (624803419321603550273743418768094694078196103221590195545418181386505237975794938296295106495909865579886249345973777060887617431640625 : Int) * 17689496641161962183879948513496002497355851615943709608555411206759631194892305147269259731285527771902241665844867170039293776569258542895176241 = (624803419321603550273743418768094694078196103221590195545418181386505237975794938296295106495909865579886249345973777060887617431640625 : Int) * 17689496641161962183879948513496002497355851615943709608555411206759631194892305147269259731285527771902241665844867170039293776569258542895176241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G008082P07LogP5 * (q11EdgeS005G008082P07LogY ^ 2)) = q11EdgeS005G008082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P07LogY ^ 2) 5 q11EdgeS005G008082P07LogP5 q11EdgeS005G008082P07LogP6 q11EdgeS005G008082P07LogP5_exact hBridge19
def q11EdgeS005G008082P07LogPositive : QI := ⟨((297766046223 : Rat) / 1099511627776), ((148883023123 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082P07LogPositive_exact : logPos q11EdgeS005G008082P07LogArgument q11EdgeS005G008082P07LogK = q11EdgeS005G008082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G008082P07LogArgument q11EdgeS005G008082P07LogK q11EdgeS005G008082P07LogDown q11EdgeS005G008082P07LogUp q11EdgeS005G008082P07LogY q11EdgeS005G008082P07LogH0 q11EdgeS005G008082P07LogP6 q11EdgeS005G008082P07LogPositive
    q11EdgeS005G008082P07LogDown_exact q11EdgeS005G008082P07LogUp_exact q11EdgeS005G008082P07LogY_exact q11EdgeS005G008082P07LogH0_exact q11EdgeS005G008082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P07LogDown = N3.frac (720748925933) (549755813888) := by simp only [q11EdgeS005G008082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P07LogUp = N3.frac (1441497851867) (1099511627776) := by simp only [q11EdgeS005G008082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P07LogY = N3.frac (170993112045) (1270504739821) := by simp only [q11EdgeS005G008082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G008082P07LogH0 = N3.frac (121282630098527802569153172066027648067476531763324201219397225676851064274202897783212259233694191464537378783189774665636) (120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211) := by simp only [q11EdgeS005G008082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082P07LogP6 = N3.frac (624803419321603550273743418768094694078196103221590195545418181386505237975794938296295106495909865579886249345973777060887617431640625) (17689496641161962183879948513496002497355851615943709608555411206759631194892305147269259731285527771902241665844867170039293776569258542895176241) := by simp only [q11EdgeS005G008082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (720748925933 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G008082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1270504739821 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1270504739821 ≤ (170993112045 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G008082P07LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (170993112045 : Int) * (121282630098527802569153172066027648067476531763324201219397225676851064274202897783212259233694191464537378783189774665636 : Int) * (153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231 : Int) = (20738494357549853934254847211853429764069842316214096560768515437523944996216272703708495963164656720361322654364574901899398959185620 : Int) * 1270504739821 * 120546770824582506889763457405344496347472409905984148779116518825918514813211834063844510461146931369030675137810667178211 := by decide +kernel
  have hBridge21 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogH0) = N3.frac (20738494357549853934254847211853429764069842316214096560768515437523944996216272703708495963164656720361322654364574901899398959185620) (153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (20738494357549853934254847211853429764069842316214096560768515437523944996216272703708495963164656720361322654364574901899398959185620 : Int) * (153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231 : Int) = (41476988715099707868509694423706859528139684632428193121537030875047889992432545407416991926329313440722645308729149803798797918371240 : Int) * 1 * 153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogH0)) = N3.frac (41476988715099707868509694423706859528139684632428193121537030875047889992432545407416991926329313440722645308729149803798797918371240) (153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17689496641161962183879948513496002497355851615943709608555411206759631194892305147269259731285527771902241665844867170039293776569258542895176241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (22474589327643932163552234946438114360026662497766445191599270470905812867752563495246269923528191835703327381910898586019077505946710331027917458147645792861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (170993112045 : Int) * (624803419321603550273743418768094694078196103221590195545418181386505237975794938296295106495909865579886249345973777060887617431640625 : Int) * (22474589327643932163552234946438114360026662497766445191599270470905812867752563495246269923528191835703327381910898586019077505946710331027917458147645792861 : Int) = (106837081086158073761027998826994171895682984269651757769971150976202823608174492882042250553440322979322378332770902030604207154641620518798828125 : Int) * 1270504739821 * 17689496641161962183879948513496002497355851615943709608555411206759631194892305147269259731285527771902241665844867170039293776569258542895176241 := by decide +kernel
  have hBridge31 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogP6) = N3.frac (106837081086158073761027998826994171895682984269651757769971150976202823608174492882042250553440322979322378332770902030604207154641620518798828125) (22474589327643932163552234946438114360026662497766445191599270470905812867752563495246269923528191835703327381910898586019077505946710331027917458147645792861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1270504739821 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (170993112045 : Int) * (170993112045 : Int) * (1614182293907626903112041 : Int) = (29238644366833924082025 : Int) * 1270504739821 * 1270504739821 := by decide +kernel
  have hBridge36 : (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) = N3.frac (29238644366833924082025) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G008082P07LogY ^ 2) = (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogY) := pow_two q11EdgeS005G008082P07LogY
  have hBridge38 : (q11EdgeS005G008082P07LogY ^ 2) = N3.frac (29238644366833924082025) (1614182293907626903112041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1614182293907626903112041 - (29238644366833924082025 : Int) * 1) * (1614182293907626903112041 : Int) = (1584943649540792979030016 : Int) * 1 * 1614182293907626903112041 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G008082P07LogY ^ 2)) = N3.frac (1584943649540792979030016) (1614182293907626903112041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (22474589327643932163552234946438114360026662497766445191599270470905812867752563495246269923528191835703327381910898586019077505946710331027917458147645792861 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1614182293907626903112041 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (22067493718231166068217512343330820825131261351368490051366459784760402180068117955999009018156776478021416693146967871467582997917990809141706295386189070336 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1584943649540792979030016 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (106837081086158073761027998826994171895682984269651757769971150976202823608174492882042250553440322979322378332770902030604207154641620518798828125 : Int) * 1614182293907626903112041 * (22067493718231166068217512343330820825131261351368490051366459784760402180068117955999009018156776478021416693146967871467582997917990809141706295386189070336 : Int) = (106837081086158073761027998826994171895682984269651757769971150976202823608174492882042250553440322979322378332770902030604207154641620518798828125 : Int) * 22474589327643932163552234946438114360026662497766445191599270470905812867752563495246269923528191835703327381910898586019077505946710331027917458147645792861 * (1584943649540792979030016 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogP6) / ((1 : Rat) - (q11EdgeS005G008082P07LogY ^ 2))) = N3.frac (106837081086158073761027998826994171895682984269651757769971150976202823608174492882042250553440322979322378332770902030604207154641620518798828125) (22067493718231166068217512343330820825131261351368490051366459784760402180068117955999009018156776478021416693146967871467582997917990809141706295386189070336) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (22067493718231166068217512343330820825131261351368490051366459784760402180068117955999009018156776478021416693146967871467582997917990809141706295386189070336 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (11033746859115583034108756171665410412565630675684245025683229892380201090034058977999504509078388239010708346573483935733791498958995404570853147693094535168 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (106837081086158073761027998826994171895682984269651757769971150976202823608174492882042250553440322979322378332770902030604207154641620518798828125 : Int) * (11033746859115583034108756171665410412565630675684245025683229892380201090034058977999504509078388239010708346573483935733791498958995404570853147693094535168 : Int) = (106837081086158073761027998826994171895682984269651757769971150976202823608174492882042250553440322979322378332770902030604207154641620518798828125 : Int) * 1 * 22067493718231166068217512343330820825131261351368490051366459784760402180068117955999009018156776478021416693146967871467582997917990809141706295386189070336 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogP6) / ((1 : Rat) - (q11EdgeS005G008082P07LogY ^ 2)))) = N3.frac (106837081086158073761027998826994171895682984269651757769971150976202823608174492882042250553440322979322378332770902030604207154641620518798828125) (11033746859115583034108756171665410412565630675684245025683229892380201090034058977999504509078388239010708346573483935733791498958995404570853147693094535168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G008082P07LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G008082P07LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G008082P07LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G008082P07LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1441497851867 : Int) * 549755813888 - (720748925933 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G008082P07LogUp - q11EdgeS005G008082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1441497851866 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (720748925933 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1441497851866 : Int) = (1 : Int) * 1099511627776 * (720748925933 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G008082P07LogUp - q11EdgeS005G008082P07LogDown) / q11EdgeS005G008082P07LogDown) = N3.frac (1) (1441497851866) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (11033746859115583034108756171665410412565630675684245025683229892380201090034058977999504509078388239010708346573483935733791498958995404570853147693094535168 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((41476988715099707868509694423706859528139684632428193121537030875047889992432545407416991926329313440722645308729149803798797918371240 : Int) * 11033746859115583034108756171665410412565630675684245025683229892380201090034058977999504509078388239010708346573483935733791498958995404570853147693094535168 - (106837081086158073761027998826994171895682984269651757769971150976202823608174492882042250553440322979322378332770902030604207154641620518798828125 : Int) * 153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231) * (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) = (32869344931861000446243708121277908420911782968052058979340633434247492561674169750213580579178825375117806963649328930442141769002028154129225387214108460545 : Int) * 153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231 * 11033746859115583034108756171665410412565630675684245025683229892380201090034058977999504509078388239010708346573483935733791498958995404570853147693094535168 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogP6) / ((1 : Rat) - (q11EdgeS005G008082P07LogY ^ 2))))) = N3.frac (32869344931861000446243708121277908420911782968052058979340633434247492561674169750213580579178825375117806963649328930442141769002028154129225387214108460545) (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G008082P07LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((32869344931861000446243708121277908420911782968052058979340633434247492561674169750213580579178825375117806963649328930442141769002028154129225387214108460545 : Int) * 1 + (0 : Int) * 121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848) * (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) = (32869344931861000446243708121277908420911782968052058979340633434247492561674169750213580579178825375117806963649328930442141769002028154129225387214108460545 : Int) * 121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogP6) / ((1 : Rat) - (q11EdgeS005G008082P07LogY ^ 2))))) + ((q11EdgeS005G008082P07LogK : Rat) * L2.lo)) = N3.frac (32869344931861000446243708121277908420911782968052058979340633434247492561674169750213580579178825375117806963649328930442141769002028154129225387214108460545) (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (11033746859115583034108756171665410412565630675684245025683229892380201090034058977999504509078388239010708346573483935733791498958995404570853147693094535168 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((41476988715099707868509694423706859528139684632428193121537030875047889992432545407416991926329313440722645308729149803798797918371240 : Int) * 11033746859115583034108756171665410412565630675684245025683229892380201090034058977999504509078388239010708346573483935733791498958995404570853147693094535168 + (106837081086158073761027998826994171895682984269651757769971150976202823608174492882042250553440322979322378332770902030604207154641620518798828125 : Int) * 153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231) * (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) = (32869344934211416230139185744020524395105654749757084633272972105186857883150631869593419422583754887293494069194421253763101613675320711531341038627682679295 : Int) * 153155243702747911546926861379010625066819718958578254015561587549166851054106435650642994866438594768262861252932115022811390795240231 * 11033746859115583034108756171665410412565630675684245025683229892380201090034058977999504509078388239010708346573483935733791498958995404570853147693094535168 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogP6) / ((1 : Rat) - (q11EdgeS005G008082P07LogY ^ 2))))) = N3.frac (32869344934211416230139185744020524395105654749757084633272972105186857883150631869593419422583754887293494069194421253763101613675320711531341038627682679295) (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1441497851866 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((32869344934211416230139185744020524395105654749757084633272972105186857883150631869593419422583754887293494069194421253763101613675320711531341038627682679295 : Int) * 1441497851866 + (1 : Int) * 121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848) * (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) = (32869344934295614215792204908875097404888282089980893722252812716982520947931113459010979776839452825766818824717222621803130927996099619363895563377568807423 : Int) * 121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 * 1441497851866 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogP6) / ((1 : Rat) - (q11EdgeS005G008082P07LogY ^ 2))))) + ((q11EdgeS005G008082P07LogUp - q11EdgeS005G008082P07LogDown) / q11EdgeS005G008082P07LogDown)) = N3.frac (32869344934295614215792204908875097404888282089980893722252812716982520947931113459010979776839452825766818824717222621803130927996099619363895563377568807423) (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G008082P07LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((32869344934295614215792204908875097404888282089980893722252812716982520947931113459010979776839452825766818824717222621803130927996099619363895563377568807423 : Int) * 1 + (0 : Int) * 121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848) * (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Int) = (32869344934295614215792204908875097404888282089980893722252812716982520947931113459010979776839452825766818824717222621803130927996099619363895563377568807423 : Int) * 121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogP6) / ((1 : Rat) - (q11EdgeS005G008082P07LogY ^ 2))))) + ((q11EdgeS005G008082P07LogUp - q11EdgeS005G008082P07LogDown) / q11EdgeS005G008082P07LogDown)) + ((q11EdgeS005G008082P07LogK : Rat) * L2.hi)) = N3.frac (32869344934295614215792204908875097404888282089980893722252812716982520947931113459010979776839452825766818824717222621803130927996099619363895563377568807423) (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Nat) := by decide +kernel
  have hInt113 : (297766046223 : Int) * 121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 ≤ (32869344931861000446243708121277908420911782968052058979340633434247492561674169750213580579178825375117806963649328930442141769002028154129225387214108460545 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (32869344931861000446243708121277908420911782968052058979340633434247492561674169750213580579178825375117806963649328930442141769002028154129225387214108460545 : Int) * 1099511627776 < ((297766046223 : Int)+1) * 121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogP6) / ((1 : Rat) - (q11EdgeS005G008082P07LogY ^ 2))))) + ((q11EdgeS005G008082P07LogK : Rat) * L2.lo))) = N3.frac (297766046223) 1099511627776 := root129_rdn_cert (297766046223 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 : Nat) := by decide +kernel
  have hInt117 : ((297766046246 : Int)-1) * 121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 < (32869344934295614215792204908875097404888282089980893722252812716982520947931113459010979776839452825766818824717222621803130927996099619363895563377568807423 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (32869344934295614215792204908875097404888282089980893722252812716982520947931113459010979776839452825766818824717222621803130927996099619363895563377568807423 : Int) * 1099511627776 ≤ (297766046246 : Int) * 121371215450271413375196317888319514538221937432526695282515528816182211990374648757994549599862270629117791812308323293071706488548949450279384624624039886848 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogP6) / ((1 : Rat) - (q11EdgeS005G008082P07LogY ^ 2))))) + ((q11EdgeS005G008082P07LogUp - q11EdgeS005G008082P07LogDown) / q11EdgeS005G008082P07LogDown)) + ((q11EdgeS005G008082P07LogK : Rat) * L2.hi))) = N3.frac (297766046246) 1099511627776 := root129_rup_cert (297766046246 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G008082P07LogPositive.lo = N3.frac (297766046223) (1099511627776) := by simp only [q11EdgeS005G008082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G008082P07LogPositive.hi = N3.frac (148883023123) (549755813888) := by simp only [q11EdgeS005G008082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (297766046223 : Int) * 1099511627776 = (297766046223 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogP6) / ((1 : Rat) - (q11EdgeS005G008082P07LogY ^ 2))))) + ((q11EdgeS005G008082P07LogK : Rat) * L2.lo))) = q11EdgeS005G008082P07LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (297766046246 : Int) * 549755813888 = (148883023123 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G008082P07LogY * q11EdgeS005G008082P07LogP6) / ((1 : Rat) - (q11EdgeS005G008082P07LogY ^ 2))))) + ((q11EdgeS005G008082P07LogUp - q11EdgeS005G008082P07LogDown) / q11EdgeS005G008082P07LogDown)) + ((q11EdgeS005G008082P07LogK : Rat) * L2.hi))) = q11EdgeS005G008082P07LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G008082P07LogValue : QI := ⟨((297766046223 : Rat) / 1099511627776), ((148883023123 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082P07LogValue_exact : logI q11EdgeS005G008082P07LogArgument = q11EdgeS005G008082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G008082P07LogArgument q11EdgeS005G008082P07LogK q11EdgeS005G008082P07LogPositive q11EdgeS005G008082P07LogValue q11EdgeS005G008082P07LogK_exact q11EdgeS005G008082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P07LogArgument = N3.frac (134553927695864550985243830163298292445529) (102631861624341704159722031473043156640625) := by simp only [q11EdgeS005G008082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (102631861624341704159722031473043156640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 102631861624341704159722031473043156640625 < (134553927695864550985243830163298292445529 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G008082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P07LogPositive.lo = N3.frac (297766046223) (1099511627776) := by simp only [q11EdgeS005G008082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G008082P07LogPositive.hi = N3.frac (148883023123) (549755813888) := by simp only [q11EdgeS005G008082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G008082P07LogValue.lo = N3.frac (297766046223) (1099511627776) := by simp only [q11EdgeS005G008082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G008082P07LogValue.hi = N3.frac (148883023123) (549755813888) := by simp only [q11EdgeS005G008082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (297766046223 : Int) * 1099511627776 = (297766046223 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G008082P07LogPositive.lo = q11EdgeS005G008082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (148883023123 : Int) * 549755813888 = (148883023123 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G008082P07LogPositive.hi = q11EdgeS005G008082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G008082P07AtanMagnitude : Rat := ((9056973067438388773 : Rat) / 366704102696875000000)
def q11EdgeS005G008082P07AtanReduced : Rat := ((9056973067438388773 : Rat) / 366704102696875000000)
def q11EdgeS005G008082P07AtanRatio : Rat := ((9056973067438388773 : Rat) / 366704102696875000000)
def q11EdgeS005G008082P07AtanDown : Rat := ((27156083411 : Rat) / 1099511627776)
def q11EdgeS005G008082P07AtanUp : Rat := ((6789020853 : Rat) / 274877906944)
def q11EdgeS005G008082P07AtanIndex : Nat := 0
theorem q11EdgeS005G008082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G008082P07AtanArgument = q11EdgeS005G008082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G008082P07AtanArgument = N3.frac (-9056973067438388773) (366704102696875000000) := by simp only [q11EdgeS005G008082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (366704102696875000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-9056973067438388773 : Int) * 1 < (0 : Int) * 366704102696875000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G008082P07AtanArgument) = N3.frac (9056973067438388773) (366704102696875000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-9056973067438388773) (366704102696875000000))
  have hBridge8 : q11EdgeS005G008082P07AtanMagnitude = N3.frac (9056973067438388773) (366704102696875000000) := by simp only [q11EdgeS005G008082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9056973067438388773 : Int) * 366704102696875000000 = (9056973067438388773 : Int) * 366704102696875000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G008082P07AtanArgument) = q11EdgeS005G008082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G008082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082P07AtanMagnitude = q11EdgeS005G008082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G008082P07AtanMagnitude = N3.frac (9056973067438388773) (366704102696875000000) := by simp only [q11EdgeS005G008082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (366704102696875000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (9056973067438388773 : Int) * 1 ≤ (1 : Int) * 366704102696875000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G008082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082P07AtanReduced = N3.frac (9056973067438388773) (366704102696875000000) := by simp only [q11EdgeS005G008082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9056973067438388773 : Int) * 366704102696875000000 = (9056973067438388773 : Int) * 366704102696875000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G008082P07AtanMagnitude = q11EdgeS005G008082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G008082P07AtanIndex_exact : atIdx q11EdgeS005G008082P07AtanReduced = q11EdgeS005G008082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G008082P07AtanReduced = N3.frac (9056973067438388773) (366704102696875000000) := by simp only [q11EdgeS005G008082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (366704102696875000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (9056973067438388773 : Int) * 8 < (1 : Int) * 366704102696875000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G008082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G008082P07AtanIndex]
theorem q11EdgeS005G008082P07AtanRatio_exact : (q11EdgeS005G008082P07AtanReduced - (q11EdgeS005G008082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082P07AtanReduced * ((q11EdgeS005G008082P07AtanIndex : Rat) / 4)) = q11EdgeS005G008082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G008082P07AtanReduced = N3.frac (9056973067438388773) (366704102696875000000) := by simp only [q11EdgeS005G008082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G008082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G008082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G008082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G008082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9056973067438388773 : Int) * 1 - (0 : Int) * 366704102696875000000) * (366704102696875000000 : Int) = (9056973067438388773 : Int) * 366704102696875000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G008082P07AtanReduced - ((q11EdgeS005G008082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (9056973067438388773) (366704102696875000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9056973067438388773 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 366704102696875000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G008082P07AtanReduced * ((q11EdgeS005G008082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G008082P07AtanReduced * ((q11EdgeS005G008082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (9056973067438388773 : Int) * 1 * (366704102696875000000 : Int) = (9056973067438388773 : Int) * 366704102696875000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G008082P07AtanReduced - ((q11EdgeS005G008082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P07AtanReduced * ((q11EdgeS005G008082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9056973067438388773) (366704102696875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G008082P07AtanRatio = N3.frac (9056973067438388773) (366704102696875000000) := by simp only [q11EdgeS005G008082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (366704102696875000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (9056973067438388773 : Int) * 366704102696875000000 = (9056973067438388773 : Int) * 366704102696875000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082P07AtanReduced - ((q11EdgeS005G008082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082P07AtanReduced * ((q11EdgeS005G008082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082P07AtanDown_exact : rdn q11EdgeS005G008082P07AtanRatio = q11EdgeS005G008082P07AtanDown := by
  have hBridge1 : q11EdgeS005G008082P07AtanRatio = N3.frac (9056973067438388773) (366704102696875000000) := by simp only [q11EdgeS005G008082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (366704102696875000000 : Nat) := by decide +kernel
  have hInt3 : (27156083411 : Int) * 366704102696875000000 ≤ (9056973067438388773 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9056973067438388773 : Int) * 1099511627776 < ((27156083411 : Int)+1) * 366704102696875000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G008082P07AtanRatio) = N3.frac (27156083411) 1099511627776 := root129_rdn_cert (27156083411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27156083411 : Int) * 1099511627776 = (27156083411 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G008082P07AtanRatio) = q11EdgeS005G008082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G008082P07AtanUp_exact : rup q11EdgeS005G008082P07AtanRatio = q11EdgeS005G008082P07AtanUp := by
  have hBridge1 : q11EdgeS005G008082P07AtanRatio = N3.frac (9056973067438388773) (366704102696875000000) := by simp only [q11EdgeS005G008082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (366704102696875000000 : Nat) := by decide +kernel
  have hInt3 : ((27156083412 : Int)-1) * 366704102696875000000 < (9056973067438388773 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9056973067438388773 : Int) * 1099511627776 ≤ (27156083412 : Int) * 366704102696875000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G008082P07AtanRatio) = N3.frac (27156083412) 1099511627776 := root129_rup_cert (27156083412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G008082P07AtanUp = N3.frac (6789020853) (274877906944) := by simp only [q11EdgeS005G008082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27156083412 : Int) * 274877906944 = (6789020853 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G008082P07AtanRatio) = q11EdgeS005G008082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G008082P07AtanH0 : Rat := ((8945677148993484726285746349625024746499560797047307312065008059710758005661516973688149154053667647578011953183003668852973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G008082P07AtanH1 : Rat := ((2466162463999676474195995293138427104365702855952262513262561629211239157287666977823859169513392027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G008082P07AtanH2 : Rat := ((1223891763543656123744166122925533426831322384395114564785227917186189713693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G008082P07AtanH3 : Rat := ((144620048870047282606014877879818490040163725946415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G008082P07AtanH4 : Rat := ((13291546939964894217213647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G008082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082P07AtanP1 : Rat := ((737452866225189394921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G008082P07AtanP2 : Rat := ((543836729903747085405304850756886100596241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G008082P07AtanP3 : Rat := ((401053955226052456414128946527405833505751624144088648117091961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G008082P07AtanP4 : Rat := ((295758388792401159356968052945499602327713046500178846926335307413483050655703330081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G008082P07AtanP5 : Rat := ((218107871525100166604489492673392956826356804605371984269494074586689051284872373748224487344625127918601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G008082P07AtanP6 : Rat := ((160844275002460488415802776820460917933034712518623934089580064997744107175821465084467258048746167382400476718027983330825521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G008082P07AtanH6_exact : hsum (-q11EdgeS005G008082P07AtanDown ^ 2) 6 0 = q11EdgeS005G008082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge8 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (-737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G008082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G008082P07AtanH5_exact : hsum (-q11EdgeS005G008082P07AtanDown ^ 2) 5 1 = q11EdgeS005G008082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge8 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (-737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-737452866225189394921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH6)) = q11EdgeS005G008082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P07AtanDown ^ 2) 5 0 q11EdgeS005G008082P07AtanH6 q11EdgeS005G008082P07AtanH5 q11EdgeS005G008082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aec90c5db8728324 : q11EdgeS005G008082P07AtanH4 = N3.frac (13291546939964894217213647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanH4_exact : hsum (-q11EdgeS005G008082P07AtanDown ^ 2) 4 2 = q11EdgeS005G008082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge8 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (-737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P07AtanH4 = N3.frac (13291546939964894217213647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aec90c5db8728324
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-737452866225189394921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-737452866225189394921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH5) = N3.frac (-737452866225189394921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-737452866225189394921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291546939964894217213647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH5)) = N3.frac (13291546939964894217213647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291546939964894217213647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291546939964894217213647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH5)) = q11EdgeS005G008082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P07AtanDown ^ 2) 4 1 q11EdgeS005G008082P07AtanH5 q11EdgeS005G008082P07AtanH4 q11EdgeS005G008082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f3a920c5e4b4b539 : q11EdgeS005G008082P07AtanH3 = N3.frac (144620048870047282606014877879818490040163725946415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanH3_exact : hsum (-q11EdgeS005G008082P07AtanDown ^ 2) 3 3 = q11EdgeS005G008082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge8 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (-737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P07AtanH3 = N3.frac (144620048870047282606014877879818490040163725946415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3a920c5e4b4b539
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P07AtanH4 = N3.frac (13291546939964894217213647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aec90c5db8728324
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-737452866225189394921 : Int) * (13291546939964894217213647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9801889387443756592845794156218415110513686887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH4) = N3.frac (-9801889387443756592845794156218415110513686887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9801889387443756592845794156218415110513686887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144620048870047282606014877879818490040163725946415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH4)) = N3.frac (144620048870047282606014877879818490040163725946415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144620048870047282606014877879818490040163725946415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144620048870047282606014877879818490040163725946415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH4)) = q11EdgeS005G008082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P07AtanDown ^ 2) 3 2 q11EdgeS005G008082P07AtanH4 q11EdgeS005G008082P07AtanH3 q11EdgeS005G008082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b8d3a09f8d1b52e0 : q11EdgeS005G008082P07AtanH2 = N3.frac (1223891763543656123744166122925533426831322384395114564785227917186189713693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanH2_exact : hsum (-q11EdgeS005G008082P07AtanDown ^ 2) 2 4 = q11EdgeS005G008082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge8 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (-737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P07AtanH2 = N3.frac (1223891763543656123744166122925533426831322384395114564785227917186189713693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8d3a09f8d1b52e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P07AtanH3 = N3.frac (144620048870047282606014877879818490040163725946415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3a920c5e4b4b539
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-737452866225189394921 : Int) * (144620048870047282606014877879818490040163725946415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-106650469552843331411809017861820927424791227937874638609036061919158215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH3) = N3.frac (-106650469552843331411809017861820927424791227937874638609036061919158215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-106650469552843331411809017861820927424791227937874638609036061919158215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223891763543656123744166122925533426831322384395114564785227917186189713693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH3)) = N3.frac (1223891763543656123744166122925533426831322384395114564785227917186189713693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223891763543656123744166122925533426831322384395114564785227917186189713693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223891763543656123744166122925533426831322384395114564785227917186189713693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH3)) = q11EdgeS005G008082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P07AtanDown ^ 2) 2 3 q11EdgeS005G008082P07AtanH3 q11EdgeS005G008082P07AtanH2 q11EdgeS005G008082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b25209dfb21803d5 : q11EdgeS005G008082P07AtanH1 = N3.frac (2466162463999676474195995293138427104365702855952262513262561629211239157287666977823859169513392027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanH1_exact : hsum (-q11EdgeS005G008082P07AtanDown ^ 2) 1 5 = q11EdgeS005G008082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge8 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (-737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P07AtanH1 = N3.frac (2466162463999676474195995293138427104365702855952262513262561629211239157287666977823859169513392027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b25209dfb21803d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P07AtanH2 = N3.frac (1223891763543656123744166122925533426831322384395114564785227917186189713693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8d3a09f8d1b52e0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-737452866225189394921 : Int) * (1223891763543656123744166122925533426831322384395114564785227917186189713693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-902562488974670970254777487405588000420867369671436026271427823424625988972857452662040898353253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH2) = N3.frac (-902562488974670970254777487405588000420867369671436026271427823424625988972857452662040898353253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-902562488974670970254777487405588000420867369671436026271427823424625988972857452662040898353253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466162463999676474195995293138427104365702855952262513262561629211239157287666977823859169513392027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH2)) = N3.frac (2466162463999676474195995293138427104365702855952262513262561629211239157287666977823859169513392027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466162463999676474195995293138427104365702855952262513262561629211239157287666977823859169513392027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466162463999676474195995293138427104365702855952262513262561629211239157287666977823859169513392027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH2)) = q11EdgeS005G008082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P07AtanDown ^ 2) 1 4 q11EdgeS005G008082P07AtanH2 q11EdgeS005G008082P07AtanH1 q11EdgeS005G008082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ff67e3a990b2bf52 : q11EdgeS005G008082P07AtanH0 = N3.frac (8945677148993484726285746349625024746499560797047307312065008059710758005661516973688149154053667647578011953183003668852973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanH0_exact : hsum (-q11EdgeS005G008082P07AtanDown ^ 2) 0 6 = q11EdgeS005G008082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge8 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (-737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082P07AtanH0 = N3.frac (8945677148993484726285746349625024746499560797047307312065008059710758005661516973688149154053667647578011953183003668852973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff67e3a990b2bf52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G008082P07AtanH1 = N3.frac (2466162463999676474195995293138427104365702855952262513262561629211239157287666977823859169513392027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b25209dfb21803d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-737452866225189394921 : Int) * (2466162463999676474195995293138427104365702855952262513262561629211239157287666977823859169513392027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1818678577653536872013581365411398052869775105952159893226610702586004626837765703571995062009938347392537702566395694867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH1) = N3.frac (-1818678577653536872013581365411398052869775105952159893226610702586004626837765703571995062009938347392537702566395694867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1818678577653536872013581365411398052869775105952159893226610702586004626837765703571995062009938347392537702566395694867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945677148993484726285746349625024746499560797047307312065008059710758005661516973688149154053667647578011953183003668852973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH1)) = N3.frac (8945677148993484726285746349625024746499560797047307312065008059710758005661516973688149154053667647578011953183003668852973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945677148993484726285746349625024746499560797047307312065008059710758005661516973688149154053667647578011953183003668852973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945677148993484726285746349625024746499560797047307312065008059710758005661516973688149154053667647578011953183003668852973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G008082P07AtanDown ^ 2)) * q11EdgeS005G008082P07AtanH1)) = q11EdgeS005G008082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G008082P07AtanDown ^ 2) 0 5 q11EdgeS005G008082P07AtanH1 q11EdgeS005G008082P07AtanH0 q11EdgeS005G008082P07AtanH1_exact hBridge33
theorem q11EdgeS005G008082P07AtanP0_exact : (q11EdgeS005G008082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G008082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3df8189f39659aca : q11EdgeS005G008082P07AtanP1 = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanP1_exact : (q11EdgeS005G008082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G008082P07AtanP1 = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3df8189f39659aca
  have hBridge2 : q11EdgeS005G008082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge10 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (737452866225189394921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P07AtanP0 * (q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (737452866225189394921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (737452866225189394921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P07AtanP0 * (q11EdgeS005G008082P07AtanDown ^ 2)) = q11EdgeS005G008082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P07AtanDown ^ 2) 0 q11EdgeS005G008082P07AtanP0 q11EdgeS005G008082P07AtanP1 q11EdgeS005G008082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_614b96fafd64c0e7 : q11EdgeS005G008082P07AtanP2 = N3.frac (543836729903747085405304850756886100596241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanP2_exact : (q11EdgeS005G008082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G008082P07AtanP2 = N3.frac (543836729903747085405304850756886100596241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_614b96fafd64c0e7
  have hBridge2 : q11EdgeS005G008082P07AtanP1 = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3df8189f39659aca
  have hBridge3 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge10 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (737452866225189394921 : Int) * (737452866225189394921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (543836729903747085405304850756886100596241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P07AtanP1 * (q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (543836729903747085405304850756886100596241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (543836729903747085405304850756886100596241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (543836729903747085405304850756886100596241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P07AtanP1 * (q11EdgeS005G008082P07AtanDown ^ 2)) = q11EdgeS005G008082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P07AtanDown ^ 2) 1 q11EdgeS005G008082P07AtanP1 q11EdgeS005G008082P07AtanP2 q11EdgeS005G008082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99d6771365a152fa : q11EdgeS005G008082P07AtanP3 = N3.frac (401053955226052456414128946527405833505751624144088648117091961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanP3_exact : (q11EdgeS005G008082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G008082P07AtanP3 = N3.frac (401053955226052456414128946527405833505751624144088648117091961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99d6771365a152fa
  have hBridge2 : q11EdgeS005G008082P07AtanP2 = N3.frac (543836729903747085405304850756886100596241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_614b96fafd64c0e7
  have hBridge3 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge10 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (543836729903747085405304850756886100596241 : Int) * (737452866225189394921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (401053955226052456414128946527405833505751624144088648117091961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P07AtanP2 * (q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (401053955226052456414128946527405833505751624144088648117091961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (401053955226052456414128946527405833505751624144088648117091961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (401053955226052456414128946527405833505751624144088648117091961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P07AtanP2 * (q11EdgeS005G008082P07AtanDown ^ 2)) = q11EdgeS005G008082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P07AtanDown ^ 2) 2 q11EdgeS005G008082P07AtanP2 q11EdgeS005G008082P07AtanP3 q11EdgeS005G008082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a48837b12095dd23 : q11EdgeS005G008082P07AtanP4 = N3.frac (295758388792401159356968052945499602327713046500178846926335307413483050655703330081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanP4_exact : (q11EdgeS005G008082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G008082P07AtanP4 = N3.frac (295758388792401159356968052945499602327713046500178846926335307413483050655703330081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a48837b12095dd23
  have hBridge2 : q11EdgeS005G008082P07AtanP3 = N3.frac (401053955226052456414128946527405833505751624144088648117091961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99d6771365a152fa
  have hBridge3 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge10 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (401053955226052456414128946527405833505751624144088648117091961 : Int) * (737452866225189394921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (295758388792401159356968052945499602327713046500178846926335307413483050655703330081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P07AtanP3 * (q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (295758388792401159356968052945499602327713046500178846926335307413483050655703330081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (295758388792401159356968052945499602327713046500178846926335307413483050655703330081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (295758388792401159356968052945499602327713046500178846926335307413483050655703330081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P07AtanP3 * (q11EdgeS005G008082P07AtanDown ^ 2)) = q11EdgeS005G008082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P07AtanDown ^ 2) 3 q11EdgeS005G008082P07AtanP3 q11EdgeS005G008082P07AtanP4 q11EdgeS005G008082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_297c93ff3a50462d : q11EdgeS005G008082P07AtanP5 = N3.frac (218107871525100166604489492673392956826356804605371984269494074586689051284872373748224487344625127918601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanP5_exact : (q11EdgeS005G008082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G008082P07AtanP5 = N3.frac (218107871525100166604489492673392956826356804605371984269494074586689051284872373748224487344625127918601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_297c93ff3a50462d
  have hBridge2 : q11EdgeS005G008082P07AtanP4 = N3.frac (295758388792401159356968052945499602327713046500178846926335307413483050655703330081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a48837b12095dd23
  have hBridge3 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge10 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (295758388792401159356968052945499602327713046500178846926335307413483050655703330081 : Int) * (737452866225189394921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (218107871525100166604489492673392956826356804605371984269494074586689051284872373748224487344625127918601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P07AtanP4 * (q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (218107871525100166604489492673392956826356804605371984269494074586689051284872373748224487344625127918601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218107871525100166604489492673392956826356804605371984269494074586689051284872373748224487344625127918601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (218107871525100166604489492673392956826356804605371984269494074586689051284872373748224487344625127918601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P07AtanP4 * (q11EdgeS005G008082P07AtanDown ^ 2)) = q11EdgeS005G008082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P07AtanDown ^ 2) 4 q11EdgeS005G008082P07AtanP4 q11EdgeS005G008082P07AtanP5 q11EdgeS005G008082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1f54df65f9107759 : q11EdgeS005G008082P07AtanP6 = N3.frac (160844275002460488415802776820460917933034712518623934089580064997744107175821465084467258048746167382400476718027983330825521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanP6_exact : (q11EdgeS005G008082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G008082P07AtanP6 = N3.frac (160844275002460488415802776820460917933034712518623934089580064997744107175821465084467258048746167382400476718027983330825521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1f54df65f9107759
  have hBridge2 : q11EdgeS005G008082P07AtanP5 = N3.frac (218107871525100166604489492673392956826356804605371984269494074586689051284872373748224487344625127918601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_297c93ff3a50462d
  have hBridge3 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27156083411 : Int) * (27156083411 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (737452866225189394921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G008082P07AtanDown ^ 2) = (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanDown) := pow_two q11EdgeS005G008082P07AtanDown
  have hBridge10 : (q11EdgeS005G008082P07AtanDown ^ 2) = N3.frac (737452866225189394921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218107871525100166604489492673392956826356804605371984269494074586689051284872373748224487344625127918601 : Int) * (737452866225189394921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (160844275002460488415802776820460917933034712518623934089580064997744107175821465084467258048746167382400476718027983330825521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G008082P07AtanP5 * (q11EdgeS005G008082P07AtanDown ^ 2)) = N3.frac (160844275002460488415802776820460917933034712518623934089580064997744107175821465084467258048746167382400476718027983330825521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (160844275002460488415802776820460917933034712518623934089580064997744107175821465084467258048746167382400476718027983330825521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (160844275002460488415802776820460917933034712518623934089580064997744107175821465084467258048746167382400476718027983330825521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082P07AtanP5 * (q11EdgeS005G008082P07AtanDown ^ 2)) = q11EdgeS005G008082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082P07AtanDown ^ 2) 5 q11EdgeS005G008082P07AtanP5 q11EdgeS005G008082P07AtanP6 q11EdgeS005G008082P07AtanP5_exact hBridge19
def q11EdgeS005G008082P07AtanSeries : QI := ⟨((3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Rat) / (45045 * 2 ^ 520)), ((3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G008082P07AtanShifted : QI := ⟨((3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Rat) / (45045 * 2 ^ 520)), ((3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G008082P07AtanPositive : QI := ⟨((3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Rat) / (45045 * 2 ^ 520)), ((3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G008082P07AtanValue : QI := ⟨((-27150563635 : Rat) / 1099511627776), ((-27150563633 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6c5db0d8e1bf90e6 : q11EdgeS005G008082P07AtanSeries.lo = N3.frac (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34fd138d4d993a53 : q11EdgeS005G008082P07AtanSeries.hi = N3.frac (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanSeries_exact : atser q11EdgeS005G008082P07AtanRatio = q11EdgeS005G008082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G008082P07AtanRatio q11EdgeS005G008082P07AtanDown q11EdgeS005G008082P07AtanUp q11EdgeS005G008082P07AtanH0 q11EdgeS005G008082P07AtanP6 q11EdgeS005G008082P07AtanSeries
    q11EdgeS005G008082P07AtanDown_exact q11EdgeS005G008082P07AtanUp_exact q11EdgeS005G008082P07AtanH0_exact q11EdgeS005G008082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P07AtanDown = N3.frac (27156083411) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G008082P07AtanUp = N3.frac (6789020853) (274877906944) := by simp only [q11EdgeS005G008082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G008082P07AtanH0 = N3.frac (8945677148993484726285746349625024746499560797047307312065008059710758005661516973688149154053667647578011953183003668852973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff67e3a990b2bf52
  have hBridge7 : q11EdgeS005G008082P07AtanP6 = N3.frac (160844275002460488415802776820460917933034712518623934089580064997744107175821465084467258048746167382400476718027983330825521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1f54df65f9107759
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27156083411 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G008082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (27156083411 : Int) * (8945677148993484726285746349625024746499560797047307312065008059710758005661516973688149154053667647578011953183003668852973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (242929554825943745922570232090805940588881203279482319879387565523892612935780165170267670729690487408100644730192674578890357483330903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanH0) = N3.frac (242929554825943745922570232090805940588881203279482319879387565523892612935780165170267670729690487408100644730192674578890357483330903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27156083411 : Int) * (160844275002460488415802776820460917933034712518623934089580064997744107175821465084467258048746167382400476718027983330825521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4367900548148639253651339457861854058855116365514157445077602591041540501300331348278017020070212025403034879160931442764015455763532131 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanP6) = N3.frac (4367900548148639253651339457861854058855116365514157445077602591041540501300331348278017020070212025403034879160931442764015455763532131) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (4367900548148639253651339457861854058855116365514157445077602591041540501300331348278017020070212025403034879160931442764015455763532131 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4367900548148639253651339457861854058855116365514157445077602591041540501300331348278017020070212025403034879160931442764015455763532131 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanP6) / (13 : Rat)) = N3.frac (4367900548148639253651339457861854058855116365514157445077602591041540501300331348278017020070212025403034879160931442764015455763532131) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((242929554825943745922570232090805940588881203279482319879387565523892612935780165170267670729690487408100644730192674578890357483330903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4367900548148639253651339457861854058855116365514157445077602591041540501300331348278017020070212025403034879160931442764015455763532131 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanH0) - ((q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanP6) / (13 : Rat))) = N3.frac (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((242929554825943745922570232090805940588881203279482319879387565523892612935780165170267670729690487408100644730192674578890357483330903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4367900548148639253651339457861854058855116365514157445077602591041540501300331348278017020070212025403034879160931442764015455763532131 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3817889545295423484678270460062575723826628011990212112186789764796676145356464327072102156913874712108341292672540783126885633062309672753445848508487113673979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanH0) + ((q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanP6) / (13 : Rat))) = N3.frac (3817889545295423484678270460062575723826628011990212112186789764796676145356464327072102156913874712108341292672540783126885633062309672753445848508487113673979) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((6789020853 : Int) * 1099511627776 - (27156083411 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G008082P07AtanUp - q11EdgeS005G008082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3817889545295423484678270460062575723826628011990212112186789764796676145356464327072102156913874712108341292672540783126885633062309672753445848508487113673979 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanH0) + ((q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P07AtanUp - q11EdgeS005G008082P07AtanDown)) = N3.frac (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G008082P07AtanSeries.lo = N3.frac (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c5db0d8e1bf90e6
  have hBridge52 : q11EdgeS005G008082P07AtanSeries.hi = N3.frac (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34fd138d4d993a53
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanH0) - ((q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanP6) / (13 : Rat))) = q11EdgeS005G008082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanH0) + ((q11EdgeS005G008082P07AtanDown * q11EdgeS005G008082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G008082P07AtanUp - q11EdgeS005G008082P07AtanDown)) = q11EdgeS005G008082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_af3cacd4dc399f44 : q11EdgeS005G008082P07AtanShifted.lo = N3.frac (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a225bc60d53d5717 : q11EdgeS005G008082P07AtanShifted.hi = N3.frac (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanShifted_exact : atanS q11EdgeS005G008082P07AtanReduced = q11EdgeS005G008082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G008082P07AtanReduced q11EdgeS005G008082P07AtanRatio q11EdgeS005G008082P07AtanIndex q11EdgeS005G008082P07AtanSeries q11EdgeS005G008082P07AtanShifted
    q11EdgeS005G008082P07AtanIndex_exact q11EdgeS005G008082P07AtanRatio_exact q11EdgeS005G008082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P07AtanSeries.lo = N3.frac (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c5db0d8e1bf90e6
  have hBridge5 : q11EdgeS005G008082P07AtanSeries.hi = N3.frac (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34fd138d4d993a53
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G008082P07AtanSeries.lo) = N3.frac (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G008082P07AtanSeries.hi) = N3.frac (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G008082P07AtanShifted.lo = N3.frac (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af3cacd4dc399f44
  have hBridge17 : q11EdgeS005G008082P07AtanShifted.hi = N3.frac (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a225bc60d53d5717
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G008082P07AtanSeries.lo) = q11EdgeS005G008082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G008082P07AtanSeries.hi) = q11EdgeS005G008082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G008082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f7f1e650524c47b9 : q11EdgeS005G008082P07AtanPositive.lo = N3.frac (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5682818ccb50ad1b : q11EdgeS005G008082P07AtanPositive.hi = N3.frac (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G008082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082P07AtanPositive_exact : atanP q11EdgeS005G008082P07AtanMagnitude = q11EdgeS005G008082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082P07AtanMagnitude q11EdgeS005G008082P07AtanReduced q11EdgeS005G008082P07AtanShifted q11EdgeS005G008082P07AtanPositive
    q11EdgeS005G008082P07AtanReduced_exact q11EdgeS005G008082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P07AtanMagnitude = N3.frac (9056973067438388773) (366704102696875000000) := by simp only [q11EdgeS005G008082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (366704102696875000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (9056973067438388773 : Int) * 1 ≤ (1 : Int) * 366704102696875000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P07AtanShifted.lo = N3.frac (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af3cacd4dc399f44
  have hBridge10 : q11EdgeS005G008082P07AtanShifted.hi = N3.frac (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a225bc60d53d5717
  have hBridge11 : q11EdgeS005G008082P07AtanPositive.lo = N3.frac (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7f1e650524c47b9
  have hBridge12 : q11EdgeS005G008082P07AtanPositive.hi = N3.frac (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5682818ccb50ad1b
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G008082P07AtanShifted.lo = q11EdgeS005G008082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G008082P07AtanShifted.hi = q11EdgeS005G008082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G008082P07AtanValue_exact : atanI q11EdgeS005G008082P07AtanArgument = q11EdgeS005G008082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G008082P07AtanArgument q11EdgeS005G008082P07AtanMagnitude q11EdgeS005G008082P07AtanPositive q11EdgeS005G008082P07AtanValue
    q11EdgeS005G008082P07AtanMagnitude_exact q11EdgeS005G008082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P07AtanArgument = N3.frac (-9056973067438388773) (366704102696875000000) := by simp only [q11EdgeS005G008082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (366704102696875000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-9056973067438388773 : Int) * 1 < (0 : Int) * 366704102696875000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G008082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G008082P07AtanPositive.lo = N3.frac (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7f1e650524c47b9
  have hBridge10 : q11EdgeS005G008082P07AtanPositive.hi = N3.frac (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5682818ccb50ad1b
  have hBridge11 : (-q11EdgeS005G008082P07AtanPositive.hi) = N3.frac (-3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (-27150563635 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) ≤ (-3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 94623961995318699652338344464287221112499049793189061787377459223205158134664932341634074337697554585559392245819372523488353142234008072870840505484635931672576 rfl
  have hInt14 : (-3817889545436042648127254330125159771042661188232657715523133390287126870602789197047238499272193900520836288513435187239249394390635126817919389320108954651899 : Int) * 1099511627776 < ((-27150563635 : Int)+1) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 59988443304972957653341516283023457623451806754288534295709344036301238213408776092296275169100055628916763927495255101652726832489610037397858046702002943033343 rfl
  have hBridge15 : (rdn (-q11EdgeS005G008082P07AtanPositive.hi)) = N3.frac (-27150563635) 1099511627776 := root129_rdn_cert (-27150563635 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G008082P07AtanPositive.lo) = N3.frac (-3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : ((-27150563633 : Int)-1) * ((45045 * 2 ^ 520 : Nat) : Int) < (-3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 94623962028600422723032394016529667524712671694537812396184571151425397449228868004142227809873284835119775828831533868574955740699781548974605784149596261318655 rfl
  have hInt19 : (-3817889545295423484648000909263905653798824229547229463558923808383663034262076541116184281239863415864774634723454213790842601349724417855091221400045836006149 : Int) * 1099511627776 ≤ (-27150563633 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59988443271691234582647466730781011211238184852939783686902232108080998898844840429788121696924325379356380344483093756566124234023836561294092768037042613387264 rfl
  have hBridge20 : (rup (-q11EdgeS005G008082P07AtanPositive.lo)) = N3.frac (-27150563633) 1099511627776 := root129_rup_cert (-27150563633 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G008082P07AtanValue.lo = N3.frac (-27150563635) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G008082P07AtanValue.hi = N3.frac (-27150563633) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-27150563635 : Int) * 1099511627776 = (-27150563635 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G008082P07AtanPositive.hi)) = q11EdgeS005G008082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-27150563633 : Int) * 1099511627776 = (-27150563633 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G008082P07AtanPositive.lo)) = q11EdgeS005G008082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G008082P07 : EV := ⟨⟨((-1050690371 : Rat) / 274877906944), ((-525345185 : Rat) / 137438953472)⟩, ⟨((297766046223 : Rat) / 2199023255552), ((148883023123 : Rat) / 1099511627776)⟩, ⟨((-27150563635 : Rat) / 1099511627776), ((-27150563633 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G008082P07AtU_exact : edge q11EdgeS005G008082P07U q11EdgeS005G008082Y = q11EdgeS005G008082P07 := by
  refine q11Edge082_exact q11EdgeS005G008082P07U q11EdgeS005G008082Y q11EdgeS005G008082P07LogArgument q11EdgeS005G008082P07AtanArgument q11EdgeS005G008082P07LogValue q11EdgeS005G008082P07AtanValue q11EdgeS005G008082P07
    q11EdgeS005G008082P07LogArgument_exact q11EdgeS005G008082P07AtanArgument_exact q11EdgeS005G008082P07LogValue_exact q11EdgeS005G008082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G008082P07U = N3.frac (-9056973067438388773) (320362078942470505625) := by simp only [q11EdgeS005G008082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (320362078942470505625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-9056973067438388773 : Int) * 1 < (0 : Int) * 320362078942470505625 := by decide +kernel
  have hBridge19 : q11EdgeS005G008082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 512579326307952809 ≤ (586726564315000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G008082P07LogValue.lo = N3.frac (297766046223) (1099511627776) := by simp only [q11EdgeS005G008082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G008082P07LogValue.hi = N3.frac (148883023123) (549755813888) := by simp only [q11EdgeS005G008082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (297766046223 : Int) * (2199023255552 : Int) = (297766046223 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.lo) = N3.frac (297766046223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (148883023123 : Int) * (1099511627776 : Int) = (148883023123 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.hi) = N3.frac (148883023123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G008082P07AtanValue.lo = N3.frac (-27150563635) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G008082P07AtanValue.hi = N3.frac (-27150563633) (1099511627776) := by simp only [q11EdgeS005G008082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((148883023123 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-950628604653 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.hi) - (1 : Rat)) = N3.frac (-950628604653) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320362078942470505625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (352241830895739158298613514240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-9056973067438388773 : Int) * (-950628604653 : Int) * (352241830895739158298613514240000 : Int) = (8609817669478756788323530760769 : Int) * 320362078942470505625 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.hi) - (1 : Rat))) = N3.frac (8609817669478756788323530760769) (352241830895739158298613514240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (586726564315000000 : Int) * (-27150563635 : Int) * (8806045772393478957465337856 : Int) = (-248905576887176995078515625 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G008082Y * q11EdgeS005G008082P07AtanValue.lo) = N3.frac (-248905576887176995078515625) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (352241830895739158298613514240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (352241830895739158298613514240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((8609817669478756788323530760769 : Int) * 8806045772393478957465337856 + (-248905576887176995078515625 : Int) * 352241830895739158298613514240000) * (352241830895739158298613514240000 : Int) = (-1346405406008323014817094239231 : Int) * 352241830895739158298613514240000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P07AtanValue.lo)) = N3.frac (-1346405406008323014817094239231) (352241830895739158298613514240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((297766046223 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1901257209329 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1901257209329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320362078942470505625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (704483661791478316597227028480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-9056973067438388773 : Int) * (-1901257209329 : Int) * (704483661791478316597227028480000 : Int) = (17219635339165823957198144463317 : Int) * 320362078942470505625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.lo) - (1 : Rat))) = N3.frac (17219635339165823957198144463317) (704483661791478316597227028480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (586726564315000000 : Int) * (-27150563633 : Int) * (8806045772393478957465337856 : Int) = (-248905576868841789943671875 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G008082Y * q11EdgeS005G008082P07AtanValue.hi) = N3.frac (-248905576868841789943671875) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (704483661791478316597227028480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (704483661791478316597227028480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((17219635339165823957198144463317 : Int) * 8806045772393478957465337856 + (-248905576868841789943671875 : Int) * 704483661791478316597227028480000) * (704483661791478316597227028480000 : Int) = (-2692810810341519238295605536683 : Int) * 704483661791478316597227028480000 * 8806045772393478957465337856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P07AtanValue.hi)) = N3.frac (-2692810810341519238295605536683) (704483661791478316597227028480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (352241830895739158298613514240000 : Nat) := by decide +kernel
  have hInt79 : (-4202761484 : Int) * 352241830895739158298613514240000 ≤ (-1346405406008323014817094239231 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1346405406008323014817094239231 : Int) * 1099511627776 < ((-4202761484 : Int)+1) * 352241830895739158298613514240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P07AtanValue.lo))) = N3.frac (-4202761484) 1099511627776 := root129_rdn_cert (-4202761484 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (704483661791478316597227028480000 : Nat) := by decide +kernel
  have hInt83 : ((-4202761480 : Int)-1) * 704483661791478316597227028480000 < (-2692810810341519238295605536683 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2692810810341519238295605536683 : Int) * 1099511627776 ≤ (-4202761480 : Int) * 704483661791478316597227028480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P07AtanValue.hi))) = N3.frac (-4202761480) 1099511627776 := root129_rup_cert (-4202761480 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G008082P07.g.lo = N3.frac (-1050690371) (274877906944) := by simp only [q11EdgeS005G008082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-4202761484 : Int) * 274877906944 = (-1050690371 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P07AtanValue.lo))) = q11EdgeS005G008082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G008082P07.g.hi = N3.frac (-525345185) (137438953472) := by simp only [q11EdgeS005G008082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-4202761480 : Int) * 137438953472 = (-525345185 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G008082Y * q11EdgeS005G008082P07AtanValue.hi))) = q11EdgeS005G008082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G008082P07.l.lo = N3.frac (297766046223) (2199023255552) := by simp only [q11EdgeS005G008082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (297766046223 : Int) * 2199023255552 = (297766046223 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.lo) = q11EdgeS005G008082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G008082P07.l.hi = N3.frac (148883023123) (1099511627776) := by simp only [q11EdgeS005G008082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (148883023123 : Int) * 1099511627776 = (148883023123 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G008082P07LogValue.hi) = q11EdgeS005G008082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G008082P07.a.lo = N3.frac (-27150563635) (1099511627776) := by simp only [q11EdgeS005G008082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-27150563635 : Int) * 1099511627776 = (-27150563635 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G008082P07AtanValue.lo = q11EdgeS005G008082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G008082P07.a.hi = N3.frac (-27150563633) (1099511627776) := by simp only [q11EdgeS005G008082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-27150563633 : Int) * 1099511627776 = (-27150563633 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G008082P07AtanValue.hi = q11EdgeS005G008082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G008082P07_exact : edge (q11EdgeS005G008082X - pinnedEdge 7) q11EdgeS005G008082Y = q11EdgeS005G008082P07 := by
  rw [q11EdgeS005G008082P07U_exact]
  exact q11EdgeS005G008082P07AtU_exact

end Li2Lean.P0.Q11Data
end
