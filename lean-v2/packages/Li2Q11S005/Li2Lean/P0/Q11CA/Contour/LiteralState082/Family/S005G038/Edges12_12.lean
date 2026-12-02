/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G038.Coordinates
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

def q11EdgeS005G038082F03U : Rat := ((3093937992178583093169861 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082F03LogArgument : Rat := ((9578492288040317765953071766309339254548998759321 : Rat) / 851310165217739393686262233285359973758025000000)
def q11EdgeS005G038082F03AtanArgument : Rat := ((3093937992178583093169861 : Rat) / 77717363531425000000000)
theorem q11EdgeS005G038082F03U_exact : q11EdgeS005G038082X + frequencyEdge 3 = q11EdgeS005G038082F03U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 2 + (7 : Int) * 922664708991158604445000) * (922664708991158604445000 : Int) = (3093937992178583093169861 : Int) * 922664708991158604445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X + frequencyEdge 3) = N3.frac (3093937992178583093169861) (922664708991158604445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082F03U = N3.frac (3093937992178583093169861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3093937992178583093169861 : Int) * 922664708991158604445000 = (3093937992178583093169861 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X + frequencyEdge 3) = q11EdgeS005G038082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082F03LogArgument_exact : q11EdgeS005G038082F03U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082F03LogArgument := by
  have hBridge1 : q11EdgeS005G038082F03U = N3.frac (3093937992178583093169861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3093937992178583093169861 : Int) * (3093937992178583093169861 : Int) * (851310165217739393686262233285359973758025000000 : Int) = (9572452299446042097406109235684339254548998759321 : Int) * 922664708991158604445000 * 922664708991158604445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F03U * q11EdgeS005G038082F03U) = N3.frac (9572452299446042097406109235684339254548998759321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03U ^ 2) = (q11EdgeS005G038082F03U * q11EdgeS005G038082F03U) := pow_two q11EdgeS005G038082F03U
  have hBridge8 : (q11EdgeS005G038082F03U ^ 2) = N3.frac (9572452299446042097406109235684339254548998759321) (851310165217739393686262233285359973758025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15543472706285000000 : Int) * (15543472706285000000 : Int) * (34052406608709575747450489331414398950321 : Int) = (241599543771026741878501225000000000000 : Int) * 184532941798231720889 * 184532941798231720889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G038082Y * q11EdgeS005G038082Y) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G038082Y ^ 2) = (q11EdgeS005G038082Y * q11EdgeS005G038082Y) := pow_two q11EdgeS005G038082Y
  have hBridge16 : (q11EdgeS005G038082Y ^ 2) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := hBridge15.trans hBridge14
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((9572452299446042097406109235684339254548998759321 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 851310165217739393686262233285359973758025000000) * (851310165217739393686262233285359973758025000000 : Int) = (9578492288040317765953071766309339254548998759321 : Int) * 851310165217739393686262233285359973758025000000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082F03U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (9578492288040317765953071766309339254548998759321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082F03LogArgument = N3.frac (9578492288040317765953071766309339254548998759321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9578492288040317765953071766309339254548998759321 : Int) * 851310165217739393686262233285359973758025000000 = (9578492288040317765953071766309339254548998759321 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082F03U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082F03AtanArgument_exact : q11EdgeS005G038082F03U / q11EdgeS005G038082Y = q11EdgeS005G038082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G038082F03U = N3.frac (3093937992178583093169861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3093937992178583093169861 : Int) * 184532941798231720889 * (77717363531425000000000 : Int) = (3093937992178583093169861 : Int) * 922664708991158604445000 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F03U / q11EdgeS005G038082Y) = N3.frac (3093937992178583093169861) (77717363531425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082F03AtanArgument = N3.frac (3093937992178583093169861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3093937992178583093169861 : Int) * 77717363531425000000000 = (3093937992178583093169861 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082F03U / q11EdgeS005G038082Y) = q11EdgeS005G038082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082F03LogK : Int := 4
def q11EdgeS005G038082F03LogDown : Rat := ((193298813067 : Rat) / 274877906944)
def q11EdgeS005G038082F03LogUp : Rat := ((773195252269 : Rat) / 1099511627776)
def q11EdgeS005G038082F03LogY : Rat := ((-81579093877 : Rat) / 468176720011)
theorem q11EdgeS005G038082F03LogK_exact : logRed q11EdgeS005G038082F03LogArgument = q11EdgeS005G038082F03LogK := by
  have hBridge1 : q11EdgeS005G038082F03LogArgument = N3.frac (9578492288040317765953071766309339254548998759321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (851310165217739393686262233285359973758025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (259251776457736694417110164556682833186690095081 : Int) * 9578492288040317765953071766309339254548998759321 + (-2916964043094734286071831330552170876886831226821 : Int) * 851310165217739393686262233285359973758025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082F03LogArgument.num = (9578492288040317765953071766309339254548998759321 : Int) ∧ q11EdgeS005G038082F03LogArgument.den = (851310165217739393686262233285359973758025000000 : Nat) := N3.canonical hInt2 (259251776457736694417110164556682833186690095081) (-2916964043094734286071831330552170876886831226821) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 162 ≤ 9578492288040317765953071766309339254548998759321 := by decide +kernel
  have hInt6 : (9578492288040317765953071766309339254548998759321 : Nat) < 2 ^ (162 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 9578492288040317765953071766309339254548998759321 = 162 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 159 ≤ 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hInt9 : (851310165217739393686262233285359973758025000000 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 851310165217739393686262233285359973758025000000 = 159 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6810481321741915149490097866282879790064200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9578492288040317765953071766309339254548998759321 : Int) * 1 * (6810481321741915149490097866282879790064200000000 : Int) = (9578492288040317765953071766309339254548998759321 : Int) * 851310165217739393686262233285359973758025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082F03LogArgument / pow2z (3 : Int)) = N3.frac (9578492288040317765953071766309339254548998759321) (6810481321741915149490097866282879790064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6810481321741915149490097866282879790064200000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 6810481321741915149490097866282879790064200000000 < (9578492288040317765953071766309339254548998759321 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G038082F03LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (162 : Int) - 159 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082F03LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9578492288040317765953071766309339254548998759321 : Int) - (Nat.log2 851310165217739393686262233285359973758025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G038082F03LogArgument (3) he hBridge42
theorem q11EdgeS005G038082F03LogDown_exact : rdn (q11EdgeS005G038082F03LogArgument / pow2z q11EdgeS005G038082F03LogK) = q11EdgeS005G038082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G038082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G038082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F03LogArgument = N3.frac (9578492288040317765953071766309339254548998759321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13620962643483830298980195732565759580128400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9578492288040317765953071766309339254548998759321 : Int) * 1 * (13620962643483830298980195732565759580128400000000 : Int) = (9578492288040317765953071766309339254548998759321 : Int) * 851310165217739393686262233285359973758025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F03LogArgument / pow2z q11EdgeS005G038082F03LogK) = N3.frac (9578492288040317765953071766309339254548998759321) (13620962643483830298980195732565759580128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13620962643483830298980195732565759580128400000000 : Nat) := by decide +kernel
  have hInt17 : (773195252268 : Int) * 13620962643483830298980195732565759580128400000000 ≤ (9578492288040317765953071766309339254548998759321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (9578492288040317765953071766309339254548998759321 : Int) * 1099511627776 < ((773195252268 : Int)+1) * 13620962643483830298980195732565759580128400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G038082F03LogArgument / pow2z q11EdgeS005G038082F03LogK)) = N3.frac (773195252268) 1099511627776 := root129_rdn_cert (773195252268 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082F03LogDown = N3.frac (193298813067) (274877906944) := by simp only [q11EdgeS005G038082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (773195252268 : Int) * 274877906944 = (193298813067 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G038082F03LogArgument / pow2z q11EdgeS005G038082F03LogK)) = q11EdgeS005G038082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082F03LogUp_exact : rup (q11EdgeS005G038082F03LogArgument / pow2z q11EdgeS005G038082F03LogK) = q11EdgeS005G038082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G038082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G038082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F03LogArgument = N3.frac (9578492288040317765953071766309339254548998759321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13620962643483830298980195732565759580128400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9578492288040317765953071766309339254548998759321 : Int) * 1 * (13620962643483830298980195732565759580128400000000 : Int) = (9578492288040317765953071766309339254548998759321 : Int) * 851310165217739393686262233285359973758025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F03LogArgument / pow2z q11EdgeS005G038082F03LogK) = N3.frac (9578492288040317765953071766309339254548998759321) (13620962643483830298980195732565759580128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13620962643483830298980195732565759580128400000000 : Nat) := by decide +kernel
  have hInt17 : ((773195252269 : Int)-1) * 13620962643483830298980195732565759580128400000000 < (9578492288040317765953071766309339254548998759321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (9578492288040317765953071766309339254548998759321 : Int) * 1099511627776 ≤ (773195252269 : Int) * 13620962643483830298980195732565759580128400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G038082F03LogArgument / pow2z q11EdgeS005G038082F03LogK)) = N3.frac (773195252269) 1099511627776 := root129_rup_cert (773195252269 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082F03LogUp = N3.frac (773195252269) (1099511627776) := by simp only [q11EdgeS005G038082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (773195252269 : Int) * 1099511627776 = (773195252269 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G038082F03LogArgument / pow2z q11EdgeS005G038082F03LogK)) = q11EdgeS005G038082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082F03LogY_exact : logCoordinate q11EdgeS005G038082F03LogDown = q11EdgeS005G038082F03LogY := by
  have hBridge1 : q11EdgeS005G038082F03LogDown = N3.frac (193298813067) (274877906944) := by simp only [q11EdgeS005G038082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((193298813067 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-81579093877 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082F03LogDown - (1 : Rat)) = N3.frac (-81579093877) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((193298813067 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (468176720011 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082F03LogDown + (1 : Rat)) = N3.frac (468176720011) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-81579093877 : Int) * 274877906944 * (468176720011 : Int) = (-81579093877 : Int) * 274877906944 * (468176720011 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082F03LogDown - (1 : Rat)) / (q11EdgeS005G038082F03LogDown + (1 : Rat))) = N3.frac (-81579093877) (468176720011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082F03LogDown = ((q11EdgeS005G038082F03LogDown - (1 : Rat)) / (q11EdgeS005G038082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082F03LogDown = N3.frac (-81579093877) (468176720011) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-81579093877 : Int) * 468176720011 = (-81579093877 : Int) * 468176720011 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082F03LogDown = q11EdgeS005G038082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082F03LogH0 : Rat := ((253021662514462980437988221520003925806534650221076263353297717778252175325579607573196505736047799024224724695817846804 : Rat) / 250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495)
def q11EdgeS005G038082F03LogH1 : Rat := ((387949851849631480339343205974870918897866865387843832578564057152546360776589139467633979376421 : Rat) / 1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095)
def q11EdgeS005G038082F03LogH2 : Rat := ((1065700653690507785887170446833698678181152668157066710183749199495407264 : Rat) / 5212716274084448807835811500822133832967792043458287889706614851055322695)
def q11EdgeS005G038082F03LogH3 : Rat := ((695924326031865785476380141162287450384227700105 : Rat) / 4756357100498486677946646597070738362754472169459)
def q11EdgeS005G038082F03LogH4 : Rat := ((2470980189782972576261492 : Rat) / 21699754674865570496171979)
def q11EdgeS005G038082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082F03LogP1 : Rat := ((6655148557792378891129 : Rat) / 219189441160258287840121)
def q11EdgeS005G038082F03LogP2 : Rat := ((44291002326285980717416713208812823634894641 : Rat) / 48044011116146330080269157546169074371257294641)
def q11EdgeS005G038082F03LogP3 : Rat := ((294763200254961043051140108529118434006675477520516295786324539689 : Rat) / 10530739947645351126941033334994209763571297057491490686275989598091561)
def q11EdgeS005G038082F03LogP4 : Rat := ((1961692887067070155516671371856341568597145612534072443258806209447679992654291170518881 : Rat) / 2308227004128392133462134567332596162706831843733786275364549001423357071472243692154287318881)
def q11EdgeS005G038082F03LogP5 : Rat := ((13055357588195979942294392744732091645253037287986688062661604328668335905517428879457617931543963382337906649 : Rat) / 505938987105919471590310700788674606663005493849206141793882114742599023780606179587344831572449403847043833472624601)
def q11EdgeS005G038082F03LogP6 : Rat := ((86885344224546265915188777550505805395642744541058207418305682947247052739509967615500089328259880989575511057303746227117736216721 : Rat) / 110896483844933612594055293385608377263445007298230578453761409042183706748221176743514968926473229617220772461537895471656433371173339416721)
theorem q11EdgeS005G038082F03LogH6_exact : hsum (q11EdgeS005G038082F03LogY ^ 2) 6 0 = q11EdgeS005G038082F03LogH6 := by
  have hBridge1 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge8 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082F03LogH5_exact : hsum (q11EdgeS005G038082F03LogY ^ 2) 5 1 = q11EdgeS005G038082F03LogH5 := by
  have hBridge1 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge8 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6655148557792378891129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 219189441160258287840121 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH6)) = q11EdgeS005G038082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F03LogY ^ 2) 5 0 q11EdgeS005G038082F03LogH6 q11EdgeS005G038082F03LogH5 q11EdgeS005G038082F03LogH6_exact hBridge32
theorem q11EdgeS005G038082F03LogH4_exact : hsum (q11EdgeS005G038082F03LogY ^ 2) 4 2 = q11EdgeS005G038082F03LogH4 := by
  have hBridge1 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge8 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F03LogH4 = N3.frac (2470980189782972576261492) (21699754674865570496171979) := by simp only [q11EdgeS005G038082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2411083852762841166241331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6655148557792378891129 : Int) * (1 : Int) * (2411083852762841166241331 : Int) = (6655148557792378891129 : Int) * 219189441160258287840121 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH5) = N3.frac (6655148557792378891129) (2411083852762841166241331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2411083852762841166241331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21699754674865570496171979 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2411083852762841166241331 + (6655148557792378891129 : Int) * 9) * (21699754674865570496171979 : Int) = (2470980189782972576261492 : Int) * 9 * 2411083852762841166241331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH5)) = N3.frac (2470980189782972576261492) (21699754674865570496171979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21699754674865570496171979 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21699754674865570496171979 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2470980189782972576261492 : Int) * 21699754674865570496171979 = (2470980189782972576261492 : Int) * 21699754674865570496171979 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH5)) = q11EdgeS005G038082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F03LogY ^ 2) 4 1 q11EdgeS005G038082F03LogH5 q11EdgeS005G038082F03LogH4 q11EdgeS005G038082F03LogH5_exact hBridge32
theorem q11EdgeS005G038082F03LogH3_exact : hsum (q11EdgeS005G038082F03LogY ^ 2) 3 3 = q11EdgeS005G038082F03LogH3 := by
  have hBridge1 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge8 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F03LogH3 = N3.frac (695924326031865785476380141162287450384227700105) (4756357100498486677946646597070738362754472169459) := by simp only [q11EdgeS005G038082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F03LogH4 = N3.frac (2470980189782972576261492) (21699754674865570496171979) := by simp only [q11EdgeS005G038082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21699754674865570496171979 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4756357100498486677946646597070738362754472169459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6655148557792378891129 : Int) * (2470980189782972576261492 : Int) * (4756357100498486677946646597070738362754472169459 : Int) = (16444740246367688626859198723610541419303104468 : Int) * 219189441160258287840121 * 21699754674865570496171979 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH4) = N3.frac (16444740246367688626859198723610541419303104468) (4756357100498486677946646597070738362754472169459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4756357100498486677946646597070738362754472169459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4756357100498486677946646597070738362754472169459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4756357100498486677946646597070738362754472169459 + (16444740246367688626859198723610541419303104468 : Int) * 7) * (4756357100498486677946646597070738362754472169459 : Int) = (695924326031865785476380141162287450384227700105 : Int) * 7 * 4756357100498486677946646597070738362754472169459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH4)) = N3.frac (695924326031865785476380141162287450384227700105) (4756357100498486677946646597070738362754472169459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4756357100498486677946646597070738362754472169459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4756357100498486677946646597070738362754472169459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (695924326031865785476380141162287450384227700105 : Int) * 4756357100498486677946646597070738362754472169459 = (695924326031865785476380141162287450384227700105 : Int) * 4756357100498486677946646597070738362754472169459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH4)) = q11EdgeS005G038082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F03LogY ^ 2) 3 2 q11EdgeS005G038082F03LogH4 q11EdgeS005G038082F03LogH3 q11EdgeS005G038082F03LogH4_exact hBridge32
theorem q11EdgeS005G038082F03LogH2_exact : hsum (q11EdgeS005G038082F03LogY ^ 2) 2 4 = q11EdgeS005G038082F03LogH2 := by
  have hBridge1 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge8 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F03LogH2 = N3.frac (1065700653690507785887170446833698678181152668157066710183749199495407264) (5212716274084448807835811500822133832967792043458287889706614851055322695) := by simp only [q11EdgeS005G038082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F03LogH3 = N3.frac (695924326031865785476380141162287450384227700105) (4756357100498486677946646597070738362754472169459) := by simp only [q11EdgeS005G038082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4756357100498486677946646597070738362754472169459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1042543254816889761567162300164426766593558408691657577941322970211064539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6655148557792378891129 : Int) * (695924326031865785476380141162287450384227700105 : Int) * (1042543254816889761567162300164426766593558408691657577941322970211064539 : Int) = (4631479774723604864001629333854382317518851893081826448485245856868545 : Int) * 219189441160258287840121 * 4756357100498486677946646597070738362754472169459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH3) = N3.frac (4631479774723604864001629333854382317518851893081826448485245856868545) (1042543254816889761567162300164426766593558408691657577941322970211064539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1042543254816889761567162300164426766593558408691657577941322970211064539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5212716274084448807835811500822133832967792043458287889706614851055322695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1042543254816889761567162300164426766593558408691657577941322970211064539 + (4631479774723604864001629333854382317518851893081826448485245856868545 : Int) * 5) * (5212716274084448807835811500822133832967792043458287889706614851055322695 : Int) = (1065700653690507785887170446833698678181152668157066710183749199495407264 : Int) * 5 * 1042543254816889761567162300164426766593558408691657577941322970211064539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH3)) = N3.frac (1065700653690507785887170446833698678181152668157066710183749199495407264) (5212716274084448807835811500822133832967792043458287889706614851055322695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5212716274084448807835811500822133832967792043458287889706614851055322695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5212716274084448807835811500822133832967792043458287889706614851055322695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1065700653690507785887170446833698678181152668157066710183749199495407264 : Int) * 5212716274084448807835811500822133832967792043458287889706614851055322695 = (1065700653690507785887170446833698678181152668157066710183749199495407264 : Int) * 5212716274084448807835811500822133832967792043458287889706614851055322695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH3)) = q11EdgeS005G038082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F03LogY ^ 2) 2 3 q11EdgeS005G038082F03LogH3 q11EdgeS005G038082F03LogH2 q11EdgeS005G038082F03LogH3_exact hBridge32
theorem q11EdgeS005G038082F03LogH1_exact : hsum (q11EdgeS005G038082F03LogY ^ 2) 1 5 = q11EdgeS005G038082F03LogH1 := by
  have hBridge1 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge8 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F03LogH1 = N3.frac (387949851849631480339343205974870918897866865387843832578564057152546360776589139467633979376421) (1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095) := by simp only [q11EdgeS005G038082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F03LogH2 = N3.frac (1065700653690507785887170446833698678181152668157066710183749199495407264) (5212716274084448807835811500822133832967792043458287889706614851055322695) := by simp only [q11EdgeS005G038082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5212716274084448807835811500822133832967792043458287889706614851055322695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6655148557792378891129 : Int) * (1065700653690507785887170446833698678181152668157066710183749199495407264 : Int) * (1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 : Int) = (7092396168446778318091002364992552051239611171769097143413471917692443983668930262176571761056 : Int) * 219189441160258287840121 * 5212716274084448807835811500822133832967792043458287889706614851055322695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH2) = N3.frac (7092396168446778318091002364992552051239611171769097143413471917692443983668930262176571761056) (1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 + (7092396168446778318091002364992552051239611171769097143413471917692443983668930262176571761056 : Int) * 3) * (1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 : Int) = (387949851849631480339343205974870918897866865387843832578564057152546360776589139467633979376421 : Int) * 3 * 1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH2)) = N3.frac (387949851849631480339343205974870918897866865387843832578564057152546360776589139467633979376421) (1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (387949851849631480339343205974870918897866865387843832578564057152546360776589139467633979376421 : Int) * 1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 = (387949851849631480339343205974870918897866865387843832578564057152546360776589139467633979376421 : Int) * 1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH2)) = q11EdgeS005G038082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F03LogY ^ 2) 1 4 q11EdgeS005G038082F03LogH2 q11EdgeS005G038082F03LogH1 q11EdgeS005G038082F03LogH2_exact hBridge32
theorem q11EdgeS005G038082F03LogH0_exact : hsum (q11EdgeS005G038082F03LogY ^ 2) 0 6 = q11EdgeS005G038082F03LogH0 := by
  have hBridge1 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge8 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F03LogH0 = N3.frac (253021662514462980437988221520003925806534650221076263353297717778252175325579607573196505736047799024224724695817846804) (250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495) := by simp only [q11EdgeS005G038082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F03LogH1 = N3.frac (387949851849631480339343205974870918897866865387843832578564057152546360776589139467633979376421) (1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095) := by simp only [q11EdgeS005G038082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6655148557792378891129 : Int) * (387949851849631480339343205974870918897866865387843832578564057152546360776589139467633979376421 : Int) * (250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 : Int) = (2581863897032842000784424629609995508346930765719223165326070980665658554179548677460814107685344119938027126868669309 : Int) * 219189441160258287840121 * 1142572367043554106063756610829635100539881762648224206305451755704561750378760627616372222846095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH1) = N3.frac (2581863897032842000784424629609995508346930765719223165326070980665658554179548677460814107685344119938027126868669309) (250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 + (2581863897032842000784424629609995508346930765719223165326070980665658554179548677460814107685344119938027126868669309 : Int) * 1) * (250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 : Int) = (253021662514462980437988221520003925806534650221076263353297717778252175325579607573196505736047799024224724695817846804 : Int) * 1 * 250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH1)) = N3.frac (253021662514462980437988221520003925806534650221076263353297717778252175325579607573196505736047799024224724695817846804) (250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (253021662514462980437988221520003925806534650221076263353297717778252175325579607573196505736047799024224724695817846804 : Int) * 250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 = (253021662514462980437988221520003925806534650221076263353297717778252175325579607573196505736047799024224724695817846804 : Int) * 250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082F03LogY ^ 2) * q11EdgeS005G038082F03LogH1)) = q11EdgeS005G038082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F03LogY ^ 2) 0 5 q11EdgeS005G038082F03LogH1 q11EdgeS005G038082F03LogH0 q11EdgeS005G038082F03LogH1_exact hBridge32
theorem q11EdgeS005G038082F03LogP0_exact : (q11EdgeS005G038082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082F03LogP0 := by
  have hBridge1 : q11EdgeS005G038082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082F03LogP1_exact : (q11EdgeS005G038082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082F03LogP1 := by
  have hBridge1 : q11EdgeS005G038082F03LogP1 = N3.frac (6655148557792378891129) (219189441160258287840121) := by simp only [q11EdgeS005G038082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge10 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6655148557792378891129 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 1 * 219189441160258287840121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F03LogP0 * (q11EdgeS005G038082F03LogY ^ 2)) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6655148557792378891129 : Int) * 219189441160258287840121 = (6655148557792378891129 : Int) * 219189441160258287840121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F03LogP0 * (q11EdgeS005G038082F03LogY ^ 2)) = q11EdgeS005G038082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F03LogY ^ 2) 0 q11EdgeS005G038082F03LogP0 q11EdgeS005G038082F03LogP1 q11EdgeS005G038082F03LogP0_exact hBridge19
theorem q11EdgeS005G038082F03LogP2_exact : (q11EdgeS005G038082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082F03LogP2 := by
  have hBridge1 : q11EdgeS005G038082F03LogP2 = N3.frac (44291002326285980717416713208812823634894641) (48044011116146330080269157546169074371257294641) := by simp only [q11EdgeS005G038082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F03LogP1 = N3.frac (6655148557792378891129) (219189441160258287840121) := by simp only [q11EdgeS005G038082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge10 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge9.trans hBridge8
  have hInt11 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (48044011116146330080269157546169074371257294641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6655148557792378891129 : Int) * (6655148557792378891129 : Int) * (48044011116146330080269157546169074371257294641 : Int) = (44291002326285980717416713208812823634894641 : Int) * 219189441160258287840121 * 219189441160258287840121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F03LogP1 * (q11EdgeS005G038082F03LogY ^ 2)) = N3.frac (44291002326285980717416713208812823634894641) (48044011116146330080269157546169074371257294641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48044011116146330080269157546169074371257294641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (48044011116146330080269157546169074371257294641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44291002326285980717416713208812823634894641 : Int) * 48044011116146330080269157546169074371257294641 = (44291002326285980717416713208812823634894641 : Int) * 48044011116146330080269157546169074371257294641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F03LogP1 * (q11EdgeS005G038082F03LogY ^ 2)) = q11EdgeS005G038082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F03LogY ^ 2) 1 q11EdgeS005G038082F03LogP1 q11EdgeS005G038082F03LogP2 q11EdgeS005G038082F03LogP1_exact hBridge19
theorem q11EdgeS005G038082F03LogP3_exact : (q11EdgeS005G038082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082F03LogP3 := by
  have hBridge1 : q11EdgeS005G038082F03LogP3 = N3.frac (294763200254961043051140108529118434006675477520516295786324539689) (10530739947645351126941033334994209763571297057491490686275989598091561) := by simp only [q11EdgeS005G038082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F03LogP2 = N3.frac (44291002326285980717416713208812823634894641) (48044011116146330080269157546169074371257294641) := by simp only [q11EdgeS005G038082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge10 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge9.trans hBridge8
  have hInt11 : (48044011116146330080269157546169074371257294641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10530739947645351126941033334994209763571297057491490686275989598091561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44291002326285980717416713208812823634894641 : Int) * (6655148557792378891129 : Int) * (10530739947645351126941033334994209763571297057491490686275989598091561 : Int) = (294763200254961043051140108529118434006675477520516295786324539689 : Int) * 48044011116146330080269157546169074371257294641 * 219189441160258287840121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F03LogP2 * (q11EdgeS005G038082F03LogY ^ 2)) = N3.frac (294763200254961043051140108529118434006675477520516295786324539689) (10530739947645351126941033334994209763571297057491490686275989598091561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10530739947645351126941033334994209763571297057491490686275989598091561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10530739947645351126941033334994209763571297057491490686275989598091561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (294763200254961043051140108529118434006675477520516295786324539689 : Int) * 10530739947645351126941033334994209763571297057491490686275989598091561 = (294763200254961043051140108529118434006675477520516295786324539689 : Int) * 10530739947645351126941033334994209763571297057491490686275989598091561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F03LogP2 * (q11EdgeS005G038082F03LogY ^ 2)) = q11EdgeS005G038082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F03LogY ^ 2) 2 q11EdgeS005G038082F03LogP2 q11EdgeS005G038082F03LogP3 q11EdgeS005G038082F03LogP2_exact hBridge19
theorem q11EdgeS005G038082F03LogP4_exact : (q11EdgeS005G038082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082F03LogP4 := by
  have hBridge1 : q11EdgeS005G038082F03LogP4 = N3.frac (1961692887067070155516671371856341568597145612534072443258806209447679992654291170518881) (2308227004128392133462134567332596162706831843733786275364549001423357071472243692154287318881) := by simp only [q11EdgeS005G038082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F03LogP3 = N3.frac (294763200254961043051140108529118434006675477520516295786324539689) (10530739947645351126941033334994209763571297057491490686275989598091561) := by simp only [q11EdgeS005G038082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge10 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge9.trans hBridge8
  have hInt11 : (10530739947645351126941033334994209763571297057491490686275989598091561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2308227004128392133462134567332596162706831843733786275364549001423357071472243692154287318881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (294763200254961043051140108529118434006675477520516295786324539689 : Int) * (6655148557792378891129 : Int) * (2308227004128392133462134567332596162706831843733786275364549001423357071472243692154287318881 : Int) = (1961692887067070155516671371856341568597145612534072443258806209447679992654291170518881 : Int) * 10530739947645351126941033334994209763571297057491490686275989598091561 * 219189441160258287840121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F03LogP3 * (q11EdgeS005G038082F03LogY ^ 2)) = N3.frac (1961692887067070155516671371856341568597145612534072443258806209447679992654291170518881) (2308227004128392133462134567332596162706831843733786275364549001423357071472243692154287318881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2308227004128392133462134567332596162706831843733786275364549001423357071472243692154287318881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2308227004128392133462134567332596162706831843733786275364549001423357071472243692154287318881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1961692887067070155516671371856341568597145612534072443258806209447679992654291170518881 : Int) * 2308227004128392133462134567332596162706831843733786275364549001423357071472243692154287318881 = (1961692887067070155516671371856341568597145612534072443258806209447679992654291170518881 : Int) * 2308227004128392133462134567332596162706831843733786275364549001423357071472243692154287318881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F03LogP3 * (q11EdgeS005G038082F03LogY ^ 2)) = q11EdgeS005G038082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F03LogY ^ 2) 3 q11EdgeS005G038082F03LogP3 q11EdgeS005G038082F03LogP4 q11EdgeS005G038082F03LogP3_exact hBridge19
theorem q11EdgeS005G038082F03LogP5_exact : (q11EdgeS005G038082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082F03LogP5 := by
  have hBridge1 : q11EdgeS005G038082F03LogP5 = N3.frac (13055357588195979942294392744732091645253037287986688062661604328668335905517428879457617931543963382337906649) (505938987105919471590310700788674606663005493849206141793882114742599023780606179587344831572449403847043833472624601) := by simp only [q11EdgeS005G038082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F03LogP4 = N3.frac (1961692887067070155516671371856341568597145612534072443258806209447679992654291170518881) (2308227004128392133462134567332596162706831843733786275364549001423357071472243692154287318881) := by simp only [q11EdgeS005G038082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge10 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge9.trans hBridge8
  have hInt11 : (2308227004128392133462134567332596162706831843733786275364549001423357071472243692154287318881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (505938987105919471590310700788674606663005493849206141793882114742599023780606179587344831572449403847043833472624601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1961692887067070155516671371856341568597145612534072443258806209447679992654291170518881 : Int) * (6655148557792378891129 : Int) * (505938987105919471590310700788674606663005493849206141793882114742599023780606179587344831572449403847043833472624601 : Int) = (13055357588195979942294392744732091645253037287986688062661604328668335905517428879457617931543963382337906649 : Int) * 2308227004128392133462134567332596162706831843733786275364549001423357071472243692154287318881 * 219189441160258287840121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F03LogP4 * (q11EdgeS005G038082F03LogY ^ 2)) = N3.frac (13055357588195979942294392744732091645253037287986688062661604328668335905517428879457617931543963382337906649) (505938987105919471590310700788674606663005493849206141793882114742599023780606179587344831572449403847043833472624601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (505938987105919471590310700788674606663005493849206141793882114742599023780606179587344831572449403847043833472624601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (505938987105919471590310700788674606663005493849206141793882114742599023780606179587344831572449403847043833472624601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13055357588195979942294392744732091645253037287986688062661604328668335905517428879457617931543963382337906649 : Int) * 505938987105919471590310700788674606663005493849206141793882114742599023780606179587344831572449403847043833472624601 = (13055357588195979942294392744732091645253037287986688062661604328668335905517428879457617931543963382337906649 : Int) * 505938987105919471590310700788674606663005493849206141793882114742599023780606179587344831572449403847043833472624601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F03LogP4 * (q11EdgeS005G038082F03LogY ^ 2)) = q11EdgeS005G038082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F03LogY ^ 2) 4 q11EdgeS005G038082F03LogP4 q11EdgeS005G038082F03LogP5 q11EdgeS005G038082F03LogP4_exact hBridge19
theorem q11EdgeS005G038082F03LogP6_exact : (q11EdgeS005G038082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082F03LogP6 := by
  have hBridge1 : q11EdgeS005G038082F03LogP6 = N3.frac (86885344224546265915188777550505805395642744541058207418305682947247052739509967615500089328259880989575511057303746227117736216721) (110896483844933612594055293385608377263445007298230578453761409042183706748221176743514968926473229617220772461537895471656433371173339416721) := by simp only [q11EdgeS005G038082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F03LogP5 = N3.frac (13055357588195979942294392744732091645253037287986688062661604328668335905517428879457617931543963382337906649) (505938987105919471590310700788674606663005493849206141793882114742599023780606179587344831572449403847043833472624601) := by simp only [q11EdgeS005G038082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge10 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge9.trans hBridge8
  have hInt11 : (505938987105919471590310700788674606663005493849206141793882114742599023780606179587344831572449403847043833472624601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (110896483844933612594055293385608377263445007298230578453761409042183706748221176743514968926473229617220772461537895471656433371173339416721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13055357588195979942294392744732091645253037287986688062661604328668335905517428879457617931543963382337906649 : Int) * (6655148557792378891129 : Int) * (110896483844933612594055293385608377263445007298230578453761409042183706748221176743514968926473229617220772461537895471656433371173339416721 : Int) = (86885344224546265915188777550505805395642744541058207418305682947247052739509967615500089328259880989575511057303746227117736216721 : Int) * 505938987105919471590310700788674606663005493849206141793882114742599023780606179587344831572449403847043833472624601 * 219189441160258287840121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F03LogP5 * (q11EdgeS005G038082F03LogY ^ 2)) = N3.frac (86885344224546265915188777550505805395642744541058207418305682947247052739509967615500089328259880989575511057303746227117736216721) (110896483844933612594055293385608377263445007298230578453761409042183706748221176743514968926473229617220772461537895471656433371173339416721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (110896483844933612594055293385608377263445007298230578453761409042183706748221176743514968926473229617220772461537895471656433371173339416721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (110896483844933612594055293385608377263445007298230578453761409042183706748221176743514968926473229617220772461537895471656433371173339416721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (86885344224546265915188777550505805395642744541058207418305682947247052739509967615500089328259880989575511057303746227117736216721 : Int) * 110896483844933612594055293385608377263445007298230578453761409042183706748221176743514968926473229617220772461537895471656433371173339416721 = (86885344224546265915188777550505805395642744541058207418305682947247052739509967615500089328259880989575511057303746227117736216721 : Int) * 110896483844933612594055293385608377263445007298230578453761409042183706748221176743514968926473229617220772461537895471656433371173339416721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F03LogP5 * (q11EdgeS005G038082F03LogY ^ 2)) = q11EdgeS005G038082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F03LogY ^ 2) 5 q11EdgeS005G038082F03LogP5 q11EdgeS005G038082F03LogP6 q11EdgeS005G038082F03LogP5_exact hBridge19
def q11EdgeS005G038082F03LogPositive : QI := ⟨((2661366733371 : Rat) / 1099511627776), ((2661366733993 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082F03LogPositive_exact : logPos q11EdgeS005G038082F03LogArgument q11EdgeS005G038082F03LogK = q11EdgeS005G038082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082F03LogArgument q11EdgeS005G038082F03LogK q11EdgeS005G038082F03LogDown q11EdgeS005G038082F03LogUp q11EdgeS005G038082F03LogY q11EdgeS005G038082F03LogH0 q11EdgeS005G038082F03LogP6 q11EdgeS005G038082F03LogPositive
    q11EdgeS005G038082F03LogDown_exact q11EdgeS005G038082F03LogUp_exact q11EdgeS005G038082F03LogY_exact q11EdgeS005G038082F03LogH0_exact q11EdgeS005G038082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F03LogDown = N3.frac (193298813067) (274877906944) := by simp only [q11EdgeS005G038082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082F03LogUp = N3.frac (773195252269) (1099511627776) := by simp only [q11EdgeS005G038082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082F03LogY = N3.frac (-81579093877) (468176720011) := by simp only [q11EdgeS005G038082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082F03LogH0 = N3.frac (253021662514462980437988221520003925806534650221076263353297717778252175325579607573196505736047799024224724695817846804) (250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495) := by simp only [q11EdgeS005G038082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082F03LogP6 = N3.frac (86885344224546265915188777550505805395642744541058207418305682947247052739509967615500089328259880989575511057303746227117736216721) (110896483844933612594055293385608377263445007298230578453761409042183706748221176743514968926473229617220772461537895471656433371173339416721) := by simp only [q11EdgeS005G038082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (193298813067 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (468176720011 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-81579093877 : Int) * 1 < (0 : Int) * 468176720011 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G038082F03LogY) = N3.frac (81579093877) (468176720011) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-81579093877) (468176720011))
  have hInt18 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-81579093877 : Int) * (253021662514462980437988221520003925806534650221076263353297717778252175325579607573196505736047799024224724695817846804 : Int) * (117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445 : Int) = (-20641277959181987351391855700400671896779833170438539292075049336161886079864921845650617890409412379556457813104604393715520419108 : Int) * 468176720011 * 250439798617430138437203796890393930298187719455357040187971646797586516771400058895735691628362454904286697568949177495 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogH0) = N3.frac (-20641277959181987351391855700400671896779833170438539292075049336161886079864921845650617890409412379556457813104604393715520419108) (117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-20641277959181987351391855700400671896779833170438539292075049336161886079864921845650617890409412379556457813104604393715520419108 : Int) * (117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445 : Int) = (-41282555918363974702783711400801343793559666340877078584150098672323772159729843691301235780818824759112915626209208787431040838216 : Int) * 1 * 117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogH0)) = N3.frac (-41282555918363974702783711400801343793559666340877078584150098672323772159729843691301235780818824759112915626209208787431040838216) (117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (110896483844933612594055293385608377263445007298230578453761409042183706748221176743514968926473229617220772461537895471656433371173339416721 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51919152067273868684329768494446433498963951567159549104465224510939284962288077136549552367076822468188482292698566554699878792802697366650057668703931 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (81579093877 : Int) * (86885344224546265915188777550505805395642744541058207418305682947247052739509967615500089328259880989575511057303746227117736216721 : Int) * (51919152067273868684329768494446433498963951567159549104465224510939284962288077136549552367076822468188482292698566554699878792802697366650057668703931 : Int) = (7088027653029719594824990603969583207204632583668916783899297117436065354148053675082111627611998700301428274924033839965822365955605276117317 : Int) * 468176720011 * 110896483844933612594055293385608377263445007298230578453761409042183706748221176743514968926473229617220772461537895471656433371173339416721 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G038082F03LogY) * q11EdgeS005G038082F03LogP6) = N3.frac (7088027653029719594824990603969583207204632583668916783899297117436065354148053675082111627611998700301428274924033839965822365955605276117317) (51919152067273868684329768494446433498963951567159549104465224510939284962288077136549552367076822468188482292698566554699878792802697366650057668703931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (468176720011 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-81579093877 : Int) * (-81579093877 : Int) * (219189441160258287840121 : Int) = (6655148557792378891129 : Int) * 468176720011 * 468176720011 := by decide +kernel
  have hBridge37 : (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) = N3.frac (6655148557792378891129) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G038082F03LogY ^ 2) = (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogY) := pow_two q11EdgeS005G038082F03LogY
  have hBridge39 : (q11EdgeS005G038082F03LogY ^ 2) = N3.frac (6655148557792378891129) (219189441160258287840121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 219189441160258287840121 - (6655148557792378891129 : Int) * 1) * (219189441160258287840121 : Int) = (212534292602465908948992 : Int) * 1 * 219189441160258287840121 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G038082F03LogY ^ 2)) = N3.frac (212534292602465908948992) (219189441160258287840121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (51919152067273868684329768494446433498963951567159549104465224510939284962288077136549552367076822468188482292698566554699878792802697366650057668703931 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (219189441160258287840121 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (50342754645147635229424344955058611780342695165414708966279636066797325319560109179942687404937089093743013991122772891705410306473784692414667777114112 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (212534292602465908948992 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (7088027653029719594824990603969583207204632583668916783899297117436065354148053675082111627611998700301428274924033839965822365955605276117317 : Int) * 219189441160258287840121 * (50342754645147635229424344955058611780342695165414708966279636066797325319560109179942687404937089093743013991122772891705410306473784692414667777114112 : Int) = (7088027653029719594824990603969583207204632583668916783899297117436065354148053675082111627611998700301428274924033839965822365955605276117317 : Int) * 51919152067273868684329768494446433498963951567159549104465224510939284962288077136549552367076822468188482292698566554699878792802697366650057668703931 * (212534292602465908948992 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G038082F03LogY) * q11EdgeS005G038082F03LogP6) / ((1 : Rat) - (q11EdgeS005G038082F03LogY ^ 2))) = N3.frac (7088027653029719594824990603969583207204632583668916783899297117436065354148053675082111627611998700301428274924033839965822365955605276117317) (50342754645147635229424344955058611780342695165414708966279636066797325319560109179942687404937089093743013991122772891705410306473784692414667777114112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (50342754645147635229424344955058611780342695165414708966279636066797325319560109179942687404937089093743013991122772891705410306473784692414667777114112 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (25171377322573817614712172477529305890171347582707354483139818033398662659780054589971343702468544546871506995561386445852705153236892346207333888557056 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (7088027653029719594824990603969583207204632583668916783899297117436065354148053675082111627611998700301428274924033839965822365955605276117317 : Int) * (25171377322573817614712172477529305890171347582707354483139818033398662659780054589971343702468544546871506995561386445852705153236892346207333888557056 : Int) = (7088027653029719594824990603969583207204632583668916783899297117436065354148053675082111627611998700301428274924033839965822365955605276117317 : Int) * 1 * 50342754645147635229424344955058611780342695165414708966279636066797325319560109179942687404937089093743013991122772891705410306473784692414667777114112 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G038082F03LogY) * q11EdgeS005G038082F03LogP6) / ((1 : Rat) - (q11EdgeS005G038082F03LogY ^ 2)))) = N3.frac (7088027653029719594824990603969583207204632583668916783899297117436065354148053675082111627611998700301428274924033839965822365955605276117317) (25171377322573817614712172477529305890171347582707354483139818033398662659780054589971343702468544546871506995561386445852705153236892346207333888557056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G038082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G038082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G038082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G038082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((773195252269 : Int) * 274877906944 - (193298813067 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G038082F03LogUp - q11EdgeS005G038082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (773195252268 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (193298813067 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (773195252268 : Int) = (1 : Int) * 1099511627776 * (193298813067 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082F03LogUp - q11EdgeS005G038082F03LogDown) / q11EdgeS005G038082F03LogDown) = N3.frac (1) (773195252268) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (25171377322573817614712172477529305890171347582707354483139818033398662659780054589971343702468544546871506995561386445852705153236892346207333888557056 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-41282555918363974702783711400801343793559666340877078584150098672323772159729843691301235780818824759112915626209208787431040838216 : Int) * 25171377322573817614712172477529305890171347582707354483139818033398662659780054589971343702468544546871506995561386445852705153236892346207333888557056 - (7088027653029719594824990603969583207204632583668916783899297117436065354148053675082111627611998700301428274924033839965822365955605276117317 : Int) * 117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445) * (4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240 : Int) = (-1462326470991396185559368355076677738596756431087247432885708800810290203606684040708431724552816858715742895345531159793871976828039786158448511770737017 : Int) * 117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445 * 25171377322573817614712172477529305890171347582707354483139818033398662659780054589971343702468544546871506995561386445852705153236892346207333888557056 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082F03LogY) * q11EdgeS005G038082F03LogP6) / ((1 : Rat) - (q11EdgeS005G038082F03LogY ^ 2))))) = N3.frac (-1462326470991396185559368355076677738596756431087247432885708800810290203606684040708431724552816858715742895345531159793871976828039786158448511770737017) (4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G038082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (396087385008304587023497434500917002857043490519210194560820577193334516416903401121642275896769509337787499834788204533166537311943744385167130624000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1462326470991396185559368355076677738596756431087247432885708800810290203606684040708431724552816858715742895345531159793871976828039786158448511770737017 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240) * (396087385008304587023497434500917002857043490519210194560820577193334516416903401121642275896769509337787499834788204533166537311943744385167130624000000000000000000000 : Int) = (958729096936923124925329998847663091406274320849016676813833068133631037890401551103102369278400780987844368726072452567728718288566703725401401759564294669033216629207 : Int) * 4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082F03LogY) * q11EdgeS005G038082F03LogP6) / ((1 : Rat) - (q11EdgeS005G038082F03LogY ^ 2))))) + ((q11EdgeS005G038082F03LogK : Rat) * L2.lo)) = N3.frac (958729096936923124925329998847663091406274320849016676813833068133631037890401551103102369278400780987844368726072452567728718288566703725401401759564294669033216629207) (396087385008304587023497434500917002857043490519210194560820577193334516416903401121642275896769509337787499834788204533166537311943744385167130624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (25171377322573817614712172477529305890171347582707354483139818033398662659780054589971343702468544546871506995561386445852705153236892346207333888557056 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-41282555918363974702783711400801343793559666340877078584150098672323772159729843691301235780818824759112915626209208787431040838216 : Int) * 25171377322573817614712172477529305890171347582707354483139818033398662659780054589971343702468544546871506995561386445852705153236892346207333888557056 + (7088027653029719594824990603969583207204632583668916783899297117436065354148053675082111627611998700301428274924033839965822365955605276117317 : Int) * 117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445) * (4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240 : Int) = (-1462326468652347060059560888784430839286793972709718680274966262123522154852782473839574011775720021603783324246059829068940809639318405393098770652022407 : Int) * 117250083476923814827467731122500071560708481672169310418121676492760247453032521066097758741351285716148847011409753439565357352445 * 25171377322573817614712172477529305890171347582707354483139818033398662659780054589971343702468544546871506995561386445852705153236892346207333888557056 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F03LogY) * q11EdgeS005G038082F03LogP6) / ((1 : Rat) - (q11EdgeS005G038082F03LogY ^ 2))))) = N3.frac (-1462326468652347060059560888784430839286793972709718680274966262123522154852782473839574011775720021603783324246059829068940809639318405393098770652022407) (4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (773195252268 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1462326468652347060059560888784430839286793972709718680274966262123522154852782473839574011775720021603783324246059829068940809639318405393098770652022407 : Int) * 773195252268 + (1 : Int) * 4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240) * (4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240 : Int) = (-1462326468646975483803703206060510478885018408153869052463000581252901304865741436574724497386351265037031304032743442541131612520615933688743523498542727 : Int) * 4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240 * 773195252268 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F03LogY) * q11EdgeS005G038082F03LogP6) / ((1 : Rat) - (q11EdgeS005G038082F03LogY ^ 2))))) + ((q11EdgeS005G038082F03LogUp - q11EdgeS005G038082F03LogDown) / q11EdgeS005G038082F03LogDown)) = N3.frac (-1462326468646975483803703206060510478885018408153869052463000581252901304865741436574724497386351265037031304032743442541131612520615933688743523498542727) (4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G038082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (396087385008304587023497434500917002857043490519210194560820577193334516416903401121642275896769509337787499834788204533166537311943744385167130624000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1462326468646975483803703206060510478885018408153869052463000581252901304865741436574724497386351265037031304032743442541131612520615933688743523498542727 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240) * (396087385008304587023497434500917002857043490519210194560820577193334516416903401121642275896769509337787499834788204533166537311943744385167130624000000000000000000000 : Int) = (958729097160504505938463835407823344867868717132027896058811144015777468163439927342473701878223820014876522633506625832582725906945759466136243456621125928617342182953 : Int) * 4153277258224679906427508458792335471878272351146713489718069975510779338863709007345271710907309850233798654267628763565696350284087237124210091611914240 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F03LogY) * q11EdgeS005G038082F03LogP6) / ((1 : Rat) - (q11EdgeS005G038082F03LogY ^ 2))))) + ((q11EdgeS005G038082F03LogUp - q11EdgeS005G038082F03LogDown) / q11EdgeS005G038082F03LogDown)) + ((q11EdgeS005G038082F03LogK : Rat) * L2.hi)) = N3.frac (958729097160504505938463835407823344867868717132027896058811144015777468163439927342473701878223820014876522633506625832582725906945759466136243456621125928617342182953) (396087385008304587023497434500917002857043490519210194560820577193334516416903401121642275896769509337787499834788204533166537311943744385167130624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (396087385008304587023497434500917002857043490519210194560820577193334516416903401121642275896769509337787499834788204533166537311943744385167130624000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2661366733371 : Int) * 396087385008304587023497434500917002857043490519210194560820577193334516416903401121642275896769509337787499834788204533166537311943744385167130624000000000000000000000 ≤ (958729096936923124925329998847663091406274320849016676813833068133631037890401551103102369278400780987844368726072452567728718288566703725401401759564294669033216629207 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (958729096936923124925329998847663091406274320849016676813833068133631037890401551103102369278400780987844368726072452567728718288566703725401401759564294669033216629207 : Int) * 1099511627776 < ((2661366733371 : Int)+1) * 396087385008304587023497434500917002857043490519210194560820577193334516416903401121642275896769509337787499834788204533166537311943744385167130624000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082F03LogY) * q11EdgeS005G038082F03LogP6) / ((1 : Rat) - (q11EdgeS005G038082F03LogY ^ 2))))) + ((q11EdgeS005G038082F03LogK : Rat) * L2.lo))) = N3.frac (2661366733371) 1099511627776 := root129_rdn_cert (2661366733371 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (396087385008304587023497434500917002857043490519210194560820577193334516416903401121642275896769509337787499834788204533166537311943744385167130624000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2661366733993 : Int)-1) * 396087385008304587023497434500917002857043490519210194560820577193334516416903401121642275896769509337787499834788204533166537311943744385167130624000000000000000000000 < (958729097160504505938463835407823344867868717132027896058811144015777468163439927342473701878223820014876522633506625832582725906945759466136243456621125928617342182953 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (958729097160504505938463835407823344867868717132027896058811144015777468163439927342473701878223820014876522633506625832582725906945759466136243456621125928617342182953 : Int) * 1099511627776 ≤ (2661366733993 : Int) * 396087385008304587023497434500917002857043490519210194560820577193334516416903401121642275896769509337787499834788204533166537311943744385167130624000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F03LogY) * q11EdgeS005G038082F03LogP6) / ((1 : Rat) - (q11EdgeS005G038082F03LogY ^ 2))))) + ((q11EdgeS005G038082F03LogUp - q11EdgeS005G038082F03LogDown) / q11EdgeS005G038082F03LogDown)) + ((q11EdgeS005G038082F03LogK : Rat) * L2.hi))) = N3.frac (2661366733993) 1099511627776 := root129_rup_cert (2661366733993 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G038082F03LogPositive.lo = N3.frac (2661366733371) (1099511627776) := by simp only [q11EdgeS005G038082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G038082F03LogPositive.hi = N3.frac (2661366733993) (1099511627776) := by simp only [q11EdgeS005G038082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2661366733371 : Int) * 1099511627776 = (2661366733371 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082F03LogY) * q11EdgeS005G038082F03LogP6) / ((1 : Rat) - (q11EdgeS005G038082F03LogY ^ 2))))) + ((q11EdgeS005G038082F03LogK : Rat) * L2.lo))) = q11EdgeS005G038082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2661366733993 : Int) * 1099511627776 = (2661366733993 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G038082F03LogY * q11EdgeS005G038082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F03LogY) * q11EdgeS005G038082F03LogP6) / ((1 : Rat) - (q11EdgeS005G038082F03LogY ^ 2))))) + ((q11EdgeS005G038082F03LogUp - q11EdgeS005G038082F03LogDown) / q11EdgeS005G038082F03LogDown)) + ((q11EdgeS005G038082F03LogK : Rat) * L2.hi))) = q11EdgeS005G038082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G038082F03LogValue : QI := ⟨((2661366733371 : Rat) / 1099511627776), ((2661366733993 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082F03LogValue_exact : logI q11EdgeS005G038082F03LogArgument = q11EdgeS005G038082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082F03LogArgument q11EdgeS005G038082F03LogK q11EdgeS005G038082F03LogPositive q11EdgeS005G038082F03LogValue q11EdgeS005G038082F03LogK_exact q11EdgeS005G038082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F03LogArgument = N3.frac (9578492288040317765953071766309339254548998759321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 851310165217739393686262233285359973758025000000 < (9578492288040317765953071766309339254548998759321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082F03LogPositive.lo = N3.frac (2661366733371) (1099511627776) := by simp only [q11EdgeS005G038082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082F03LogPositive.hi = N3.frac (2661366733993) (1099511627776) := by simp only [q11EdgeS005G038082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082F03LogValue.lo = N3.frac (2661366733371) (1099511627776) := by simp only [q11EdgeS005G038082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082F03LogValue.hi = N3.frac (2661366733993) (1099511627776) := by simp only [q11EdgeS005G038082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2661366733371 : Int) * 1099511627776 = (2661366733371 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082F03LogPositive.lo = q11EdgeS005G038082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2661366733993 : Int) * 1099511627776 = (2661366733993 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082F03LogPositive.hi = q11EdgeS005G038082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082F03AtanMagnitude : Rat := ((3093937992178583093169861 : Rat) / 77717363531425000000000)
def q11EdgeS005G038082F03AtanReduced : Rat := ((77717363531425000000000 : Rat) / 3093937992178583093169861)
def q11EdgeS005G038082F03AtanRatio : Rat := ((77717363531425000000000 : Rat) / 3093937992178583093169861)
def q11EdgeS005G038082F03AtanDown : Rat := ((27618893817 : Rat) / 1099511627776)
def q11EdgeS005G038082F03AtanUp : Rat := ((13809446909 : Rat) / 549755813888)
def q11EdgeS005G038082F03AtanIndex : Nat := 0
theorem q11EdgeS005G038082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082F03AtanArgument = q11EdgeS005G038082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082F03AtanArgument = N3.frac (3093937992178583093169861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 77717363531425000000000 ≤ (3093937992178583093169861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G038082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G038082F03AtanMagnitude = N3.frac (3093937992178583093169861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3093937992178583093169861 : Int) * 77717363531425000000000 = (3093937992178583093169861 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G038082F03AtanArgument = q11EdgeS005G038082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G038082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082F03AtanMagnitude = q11EdgeS005G038082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G038082F03AtanMagnitude = N3.frac (3093937992178583093169861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77717363531425000000000 < (3093937992178583093169861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3093937992178583093169861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3093937992178583093169861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77717363531425000000000 * (3093937992178583093169861 : Int) = (77717363531425000000000 : Int) * 1 * (3093937992178583093169861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082F03AtanMagnitude) = N3.frac (77717363531425000000000) (3093937992178583093169861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082F03AtanReduced = N3.frac (77717363531425000000000) (3093937992178583093169861) := by simp only [q11EdgeS005G038082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (3093937992178583093169861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3093937992178583093169861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77717363531425000000000 : Int) * 3093937992178583093169861 = (77717363531425000000000 : Int) * 3093937992178583093169861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082F03AtanMagnitude) = q11EdgeS005G038082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082F03AtanIndex_exact : atIdx q11EdgeS005G038082F03AtanReduced = q11EdgeS005G038082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G038082F03AtanReduced = N3.frac (77717363531425000000000) (3093937992178583093169861) := by simp only [q11EdgeS005G038082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3093937992178583093169861 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (77717363531425000000000 : Int) * 8 < (1 : Int) * 3093937992178583093169861 := by decide +kernel
  have hBridge13 : q11EdgeS005G038082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G038082F03AtanIndex]
theorem q11EdgeS005G038082F03AtanRatio_exact : (q11EdgeS005G038082F03AtanReduced - (q11EdgeS005G038082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082F03AtanReduced * ((q11EdgeS005G038082F03AtanIndex : Rat) / 4)) = q11EdgeS005G038082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G038082F03AtanReduced = N3.frac (77717363531425000000000) (3093937992178583093169861) := by simp only [q11EdgeS005G038082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G038082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G038082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3093937992178583093169861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3093937992178583093169861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77717363531425000000000 : Int) * 1 - (0 : Int) * 3093937992178583093169861) * (3093937992178583093169861 : Int) = (77717363531425000000000 : Int) * 3093937992178583093169861 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082F03AtanReduced - ((q11EdgeS005G038082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (77717363531425000000000) (3093937992178583093169861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3093937992178583093169861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77717363531425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3093937992178583093169861 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082F03AtanReduced * ((q11EdgeS005G038082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082F03AtanReduced * ((q11EdgeS005G038082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3093937992178583093169861 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3093937992178583093169861 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (77717363531425000000000 : Int) * 1 * (3093937992178583093169861 : Int) = (77717363531425000000000 : Int) * 3093937992178583093169861 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082F03AtanReduced - ((q11EdgeS005G038082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082F03AtanReduced * ((q11EdgeS005G038082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (77717363531425000000000) (3093937992178583093169861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082F03AtanRatio = N3.frac (77717363531425000000000) (3093937992178583093169861) := by simp only [q11EdgeS005G038082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3093937992178583093169861 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3093937992178583093169861 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (77717363531425000000000 : Int) * 3093937992178583093169861 = (77717363531425000000000 : Int) * 3093937992178583093169861 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082F03AtanReduced - ((q11EdgeS005G038082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082F03AtanReduced * ((q11EdgeS005G038082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082F03AtanDown_exact : rdn q11EdgeS005G038082F03AtanRatio = q11EdgeS005G038082F03AtanDown := by
  have hBridge1 : q11EdgeS005G038082F03AtanRatio = N3.frac (77717363531425000000000) (3093937992178583093169861) := by simp only [q11EdgeS005G038082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3093937992178583093169861 : Nat) := by decide +kernel
  have hInt3 : (27618893817 : Int) * 3093937992178583093169861 ≤ (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 < ((27618893817 : Int)+1) * 3093937992178583093169861 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082F03AtanRatio) = N3.frac (27618893817) 1099511627776 := root129_rdn_cert (27618893817 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27618893817 : Int) * 1099511627776 = (27618893817 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082F03AtanRatio) = q11EdgeS005G038082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082F03AtanUp_exact : rup q11EdgeS005G038082F03AtanRatio = q11EdgeS005G038082F03AtanUp := by
  have hBridge1 : q11EdgeS005G038082F03AtanRatio = N3.frac (77717363531425000000000) (3093937992178583093169861) := by simp only [q11EdgeS005G038082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3093937992178583093169861 : Nat) := by decide +kernel
  have hInt3 : ((27618893818 : Int)-1) * 3093937992178583093169861 < (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 ≤ (27618893818 : Int) * 3093937992178583093169861 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082F03AtanRatio) = N3.frac (27618893818) 1099511627776 := root129_rup_cert (27618893818 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082F03AtanUp = N3.frac (13809446909) (549755813888) := by simp only [q11EdgeS005G038082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27618893818 : Int) * 549755813888 = (13809446909 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082F03AtanRatio) = q11EdgeS005G038082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082F03AtanH0 : Rat := ((993957183819126978225902895515467013726890575132095285455850556716482972573247194436149299514784424121400234293154064478477 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G038082F03AtanH1 : Rat := ((822043817264628214036310933192680197493353087248373013737054487428161298407707815725610652833363241 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G038082F03AtanH2 : Rat := ((135985937959234978219970210223088239215667627405741402647433634174926547757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G038082F03AtanH3 : Rat := ((16068632384815787426957496928638517853398077063591 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G038082F03AtanH4 : Rat := ((13291318786099848434302535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G038082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082F03AtanP1 : Rat := ((762803295674720829489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G038082F03AtanP2 : Rat := ((581868867892215569333932930256324212001121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G038082F03AtanP3 : Rat := ((443851490078700786336286042495520921439973100203205649717857169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G038082F03AtanP4 : Rat := ((338571379422168614692239619726348857507998605227502693658351099287055622883305256641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G038082F03AtanP5 : Rat := ((258263364044366577297786346077175855499498853250127563715321491824182693666619816648880724705809545886449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G038082F03AtanP6 : Rat := ((197004145245083022565258215825630306458152110541063833461100029332866535032794706472282184387717322081564265347214277084694561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G038082F03AtanH6_exact : hsum (-q11EdgeS005G038082F03AtanDown ^ 2) 6 0 = q11EdgeS005G038082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge8 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (-762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082F03AtanH5_exact : hsum (-q11EdgeS005G038082F03AtanDown ^ 2) 5 1 = q11EdgeS005G038082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge8 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (-762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-762803295674720829489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH6)) = q11EdgeS005G038082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F03AtanDown ^ 2) 5 0 q11EdgeS005G038082F03AtanH6 q11EdgeS005G038082F03AtanH5 q11EdgeS005G038082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_72d9b50d47cede51 : q11EdgeS005G038082F03AtanH4 = N3.frac (13291318786099848434302535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanH4_exact : hsum (-q11EdgeS005G038082F03AtanDown ^ 2) 4 2 = q11EdgeS005G038082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge8 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (-762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F03AtanH4 = N3.frac (13291318786099848434302535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_72d9b50d47cede51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-762803295674720829489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-762803295674720829489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH5) = N3.frac (-762803295674720829489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-762803295674720829489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291318786099848434302535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH5)) = N3.frac (13291318786099848434302535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291318786099848434302535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291318786099848434302535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH5)) = q11EdgeS005G038082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F03AtanDown ^ 2) 4 1 q11EdgeS005G038082F03AtanH5 q11EdgeS005G038082F03AtanH4 q11EdgeS005G038082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f32e8925360be838 : q11EdgeS005G038082F03AtanH3 = N3.frac (16068632384815787426957496928638517853398077063591) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanH3_exact : hsum (-q11EdgeS005G038082F03AtanDown ^ 2) 3 3 = q11EdgeS005G038082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge8 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (-762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F03AtanH3 = N3.frac (16068632384815787426957496928638517853398077063591) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f32e8925360be838
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F03AtanH4 = N3.frac (13291318786099848434302535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_72d9b50d47cede51
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-762803295674720829489 : Int) * (13291318786099848434302535 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1126517974877810469005175891513623259597272735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH4) = N3.frac (-1126517974877810469005175891513623259597272735) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1126517974877810469005175891513623259597272735 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16068632384815787426957496928638517853398077063591 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH4)) = N3.frac (16068632384815787426957496928638517853398077063591) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16068632384815787426957496928638517853398077063591 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16068632384815787426957496928638517853398077063591 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH4)) = q11EdgeS005G038082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F03AtanDown ^ 2) 3 2 q11EdgeS005G038082F03AtanH4 q11EdgeS005G038082F03AtanH3 q11EdgeS005G038082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cb87d8e799e8e67b : q11EdgeS005G038082F03AtanH2 = N3.frac (135985937959234978219970210223088239215667627405741402647433634174926547757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanH2_exact : hsum (-q11EdgeS005G038082F03AtanDown ^ 2) 2 4 = q11EdgeS005G038082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge8 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (-762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F03AtanH2 = N3.frac (135985937959234978219970210223088239215667627405741402647433634174926547757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb87d8e799e8e67b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F03AtanH3 = N3.frac (16068632384815787426957496928638517853398077063591) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f32e8925360be838
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-762803295674720829489 : Int) * (16068632384815787426957496928638517853398077063591 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-12257205740123031588739466823297300609726530736251425586008664921034999 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH3) = N3.frac (-12257205740123031588739466823297300609726530736251425586008664921034999) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-12257205740123031588739466823297300609726530736251425586008664921034999 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135985937959234978219970210223088239215667627405741402647433634174926547757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH3)) = N3.frac (135985937959234978219970210223088239215667627405741402647433634174926547757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135985937959234978219970210223088239215667627405741402647433634174926547757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135985937959234978219970210223088239215667627405741402647433634174926547757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH3)) = q11EdgeS005G038082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F03AtanDown ^ 2) 2 3 q11EdgeS005G038082F03AtanH3 q11EdgeS005G038082F03AtanH2 q11EdgeS005G038082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8adfa0a1bff4b4dc : q11EdgeS005G038082F03AtanH1 = N3.frac (822043817264628214036310933192680197493353087248373013737054487428161298407707815725610652833363241) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanH1_exact : hsum (-q11EdgeS005G038082F03AtanDown ^ 2) 1 5 = q11EdgeS005G038082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge8 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (-762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F03AtanH1 = N3.frac (822043817264628214036310933192680197493353087248373013737054487428161298407707815725610652833363241) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8adfa0a1bff4b4dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F03AtanH2 = N3.frac (135985937959234978219970210223088239215667627405741402647433634174926547757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb87d8e799e8e67b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-762803295674720829489 : Int) * (135985937959234978219970210223088239215667627405741402647433634174926547757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-103730521640722561924141227532455542896051286312767564185510527797765339279598677743250212406173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH2) = N3.frac (-103730521640722561924141227532455542896051286312767564185510527797765339279598677743250212406173) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-103730521640722561924141227532455542896051286312767564185510527797765339279598677743250212406173 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822043817264628214036310933192680197493353087248373013737054487428161298407707815725610652833363241 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH2)) = N3.frac (822043817264628214036310933192680197493353087248373013737054487428161298407707815725610652833363241) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822043817264628214036310933192680197493353087248373013737054487428161298407707815725610652833363241 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822043817264628214036310933192680197493353087248373013737054487428161298407707815725610652833363241 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH2)) = q11EdgeS005G038082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F03AtanDown ^ 2) 1 4 q11EdgeS005G038082F03AtanH2 q11EdgeS005G038082F03AtanH1 q11EdgeS005G038082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_91a13359e6dd278b : q11EdgeS005G038082F03AtanH0 = N3.frac (993957183819126978225902895515467013726890575132095285455850556716482972573247194436149299514784424121400234293154064478477) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanH0_exact : hsum (-q11EdgeS005G038082F03AtanDown ^ 2) 0 6 = q11EdgeS005G038082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge8 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (-762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F03AtanH0 = N3.frac (993957183819126978225902895515467013726890575132095285455850556716482972573247194436149299514784424121400234293154064478477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91a13359e6dd278b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F03AtanH1 = N3.frac (822043817264628214036310933192680197493353087248373013737054487428161298407707815725610652833363241) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8adfa0a1bff4b4dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-762803295674720829489 : Int) * (822043817264628214036310933192680197493353087248373013737054487428161298407707815725610652833363241 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-209019244332828791625985705692557890046155107155766983953295551666361903236665496264161498068640981422486916353720471283 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH1) = N3.frac (-209019244332828791625985705692557890046155107155766983953295551666361903236665496264161498068640981422486916353720471283) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-209019244332828791625985705692557890046155107155766983953295551666361903236665496264161498068640981422486916353720471283 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993957183819126978225902895515467013726890575132095285455850556716482972573247194436149299514784424121400234293154064478477 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH1)) = N3.frac (993957183819126978225902895515467013726890575132095285455850556716482972573247194436149299514784424121400234293154064478477) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993957183819126978225902895515467013726890575132095285455850556716482972573247194436149299514784424121400234293154064478477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993957183819126978225902895515467013726890575132095285455850556716482972573247194436149299514784424121400234293154064478477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082F03AtanDown ^ 2)) * q11EdgeS005G038082F03AtanH1)) = q11EdgeS005G038082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F03AtanDown ^ 2) 0 5 q11EdgeS005G038082F03AtanH1 q11EdgeS005G038082F03AtanH0 q11EdgeS005G038082F03AtanH1_exact hBridge33
theorem q11EdgeS005G038082F03AtanP0_exact : (q11EdgeS005G038082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G038082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_989c8b092d9a6f7f : q11EdgeS005G038082F03AtanP1 = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanP1_exact : (q11EdgeS005G038082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G038082F03AtanP1 = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_989c8b092d9a6f7f
  have hBridge2 : q11EdgeS005G038082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge10 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (762803295674720829489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F03AtanP0 * (q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (762803295674720829489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (762803295674720829489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F03AtanP0 * (q11EdgeS005G038082F03AtanDown ^ 2)) = q11EdgeS005G038082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F03AtanDown ^ 2) 0 q11EdgeS005G038082F03AtanP0 q11EdgeS005G038082F03AtanP1 q11EdgeS005G038082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f36ba6731f60c7d6 : q11EdgeS005G038082F03AtanP2 = N3.frac (581868867892215569333932930256324212001121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanP2_exact : (q11EdgeS005G038082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G038082F03AtanP2 = N3.frac (581868867892215569333932930256324212001121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f36ba6731f60c7d6
  have hBridge2 : q11EdgeS005G038082F03AtanP1 = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_989c8b092d9a6f7f
  have hBridge3 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge10 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (762803295674720829489 : Int) * (762803295674720829489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (581868867892215569333932930256324212001121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F03AtanP1 * (q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (581868867892215569333932930256324212001121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (581868867892215569333932930256324212001121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (581868867892215569333932930256324212001121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F03AtanP1 * (q11EdgeS005G038082F03AtanDown ^ 2)) = q11EdgeS005G038082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F03AtanDown ^ 2) 1 q11EdgeS005G038082F03AtanP1 q11EdgeS005G038082F03AtanP2 q11EdgeS005G038082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_be008ef59ffe4f87 : q11EdgeS005G038082F03AtanP3 = N3.frac (443851490078700786336286042495520921439973100203205649717857169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanP3_exact : (q11EdgeS005G038082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G038082F03AtanP3 = N3.frac (443851490078700786336286042495520921439973100203205649717857169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be008ef59ffe4f87
  have hBridge2 : q11EdgeS005G038082F03AtanP2 = N3.frac (581868867892215569333932930256324212001121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f36ba6731f60c7d6
  have hBridge3 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge10 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (581868867892215569333932930256324212001121 : Int) * (762803295674720829489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (443851490078700786336286042495520921439973100203205649717857169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F03AtanP2 * (q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (443851490078700786336286042495520921439973100203205649717857169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (443851490078700786336286042495520921439973100203205649717857169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (443851490078700786336286042495520921439973100203205649717857169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F03AtanP2 * (q11EdgeS005G038082F03AtanDown ^ 2)) = q11EdgeS005G038082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F03AtanDown ^ 2) 2 q11EdgeS005G038082F03AtanP2 q11EdgeS005G038082F03AtanP3 q11EdgeS005G038082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ebd1f9f661e72ba5 : q11EdgeS005G038082F03AtanP4 = N3.frac (338571379422168614692239619726348857507998605227502693658351099287055622883305256641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanP4_exact : (q11EdgeS005G038082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G038082F03AtanP4 = N3.frac (338571379422168614692239619726348857507998605227502693658351099287055622883305256641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ebd1f9f661e72ba5
  have hBridge2 : q11EdgeS005G038082F03AtanP3 = N3.frac (443851490078700786336286042495520921439973100203205649717857169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be008ef59ffe4f87
  have hBridge3 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge10 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (443851490078700786336286042495520921439973100203205649717857169 : Int) * (762803295674720829489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (338571379422168614692239619726348857507998605227502693658351099287055622883305256641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F03AtanP3 * (q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (338571379422168614692239619726348857507998605227502693658351099287055622883305256641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (338571379422168614692239619726348857507998605227502693658351099287055622883305256641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (338571379422168614692239619726348857507998605227502693658351099287055622883305256641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F03AtanP3 * (q11EdgeS005G038082F03AtanDown ^ 2)) = q11EdgeS005G038082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F03AtanDown ^ 2) 3 q11EdgeS005G038082F03AtanP3 q11EdgeS005G038082F03AtanP4 q11EdgeS005G038082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e14cf5173f2f2ca7 : q11EdgeS005G038082F03AtanP5 = N3.frac (258263364044366577297786346077175855499498853250127563715321491824182693666619816648880724705809545886449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanP5_exact : (q11EdgeS005G038082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G038082F03AtanP5 = N3.frac (258263364044366577297786346077175855499498853250127563715321491824182693666619816648880724705809545886449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e14cf5173f2f2ca7
  have hBridge2 : q11EdgeS005G038082F03AtanP4 = N3.frac (338571379422168614692239619726348857507998605227502693658351099287055622883305256641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ebd1f9f661e72ba5
  have hBridge3 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge10 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (338571379422168614692239619726348857507998605227502693658351099287055622883305256641 : Int) * (762803295674720829489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (258263364044366577297786346077175855499498853250127563715321491824182693666619816648880724705809545886449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F03AtanP4 * (q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (258263364044366577297786346077175855499498853250127563715321491824182693666619816648880724705809545886449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (258263364044366577297786346077175855499498853250127563715321491824182693666619816648880724705809545886449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (258263364044366577297786346077175855499498853250127563715321491824182693666619816648880724705809545886449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F03AtanP4 * (q11EdgeS005G038082F03AtanDown ^ 2)) = q11EdgeS005G038082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F03AtanDown ^ 2) 4 q11EdgeS005G038082F03AtanP4 q11EdgeS005G038082F03AtanP5 q11EdgeS005G038082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f67f700757619b14 : q11EdgeS005G038082F03AtanP6 = N3.frac (197004145245083022565258215825630306458152110541063833461100029332866535032794706472282184387717322081564265347214277084694561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanP6_exact : (q11EdgeS005G038082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G038082F03AtanP6 = N3.frac (197004145245083022565258215825630306458152110541063833461100029332866535032794706472282184387717322081564265347214277084694561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f67f700757619b14
  have hBridge2 : q11EdgeS005G038082F03AtanP5 = N3.frac (258263364044366577297786346077175855499498853250127563715321491824182693666619816648880724705809545886449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e14cf5173f2f2ca7
  have hBridge3 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27618893817 : Int) * (27618893817 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (762803295674720829489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F03AtanDown ^ 2) = (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanDown) := pow_two q11EdgeS005G038082F03AtanDown
  have hBridge10 : (q11EdgeS005G038082F03AtanDown ^ 2) = N3.frac (762803295674720829489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (258263364044366577297786346077175855499498853250127563715321491824182693666619816648880724705809545886449 : Int) * (762803295674720829489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (197004145245083022565258215825630306458152110541063833461100029332866535032794706472282184387717322081564265347214277084694561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F03AtanP5 * (q11EdgeS005G038082F03AtanDown ^ 2)) = N3.frac (197004145245083022565258215825630306458152110541063833461100029332866535032794706472282184387717322081564265347214277084694561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (197004145245083022565258215825630306458152110541063833461100029332866535032794706472282184387717322081564265347214277084694561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (197004145245083022565258215825630306458152110541063833461100029332866535032794706472282184387717322081564265347214277084694561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F03AtanP5 * (q11EdgeS005G038082F03AtanDown ^ 2)) = q11EdgeS005G038082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F03AtanDown ^ 2) 5 q11EdgeS005G038082F03AtanP5 q11EdgeS005G038082F03AtanP6 q11EdgeS005G038082F03AtanP5_exact hBridge19
def q11EdgeS005G038082F03AtanSeries : QI := ⟨((431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447 : Rat) / (5005 * 2 ^ 520)), ((431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G038082F03AtanShifted : QI := ⟨((431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447 : Rat) / (5005 * 2 ^ 520)), ((431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G038082F03AtanPositive : QI := ⟨((506468177625198835005980789163637662345833942281808912380740144883578990496637316407561260105855386779062062250783995581589745365015385808773590170301097505488152889528374923 : Rat) / (95462799072265625 * 2 ^ 520)), ((506468177625496845862311983469030965246984490796235246374640805238656650439504607885426007270944592968376826100685491942657601984744429590936003675813897482334367804403263861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G038082F03AtanValue : QI := ⟨((424873934779 : Rat) / 274877906944), ((849747869559 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0cce297ce4746411 : q11EdgeS005G038082F03AtanSeries.lo = N3.frac (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa6469b6d1789e9e : q11EdgeS005G038082F03AtanSeries.hi = N3.frac (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanSeries_exact : atser q11EdgeS005G038082F03AtanRatio = q11EdgeS005G038082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082F03AtanRatio q11EdgeS005G038082F03AtanDown q11EdgeS005G038082F03AtanUp q11EdgeS005G038082F03AtanH0 q11EdgeS005G038082F03AtanP6 q11EdgeS005G038082F03AtanSeries
    q11EdgeS005G038082F03AtanDown_exact q11EdgeS005G038082F03AtanUp_exact q11EdgeS005G038082F03AtanH0_exact q11EdgeS005G038082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F03AtanDown = N3.frac (27618893817) (1099511627776) := by simp only [q11EdgeS005G038082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082F03AtanUp = N3.frac (13809446909) (549755813888) := by simp only [q11EdgeS005G038082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082F03AtanH0 = N3.frac (993957183819126978225902895515467013726890575132095285455850556716482972573247194436149299514784424121400234293154064478477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91a13359e6dd278b
  have hBridge7 : q11EdgeS005G038082F03AtanP6 = N3.frac (197004145245083022565258215825630306458152110541063833461100029332866535032794706472282184387717322081564265347214277084694561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f67f700757619b14
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27618893817 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (27618893817 : Int) * (993957183819126978225902895515467013726890575132095285455850556716482972573247194436149299514784424121400234293154064478477 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (27451997918544818545261283110194528933289072232151400437731440967372879393189037518025160689657760631454446588301544156853027744876709 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanH0) = N3.frac (27451997918544818545261283110194528933289072232151400437731440967372879393189037518025160689657760631454446588301544156853027744876709) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27618893817 : Int) * (197004145245083022565258215825630306458152110541063833461100029332866535032794706472282184387717322081564265347214277084694561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5441036569032793441579281616074952421164872495068088434581093310160026179303467610817644304265179877582312857886323755548595396136429337 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanP6) = N3.frac (5441036569032793441579281616074952421164872495068088434581093310160026179303467610817644304265179877582312857886323755548595396136429337) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5441036569032793441579281616074952421164872495068088434581093310160026179303467610817644304265179877582312857886323755548595396136429337 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5441036569032793441579281616074952421164872495068088434581093310160026179303467610817644304265179877582312857886323755548595396136429337 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanP6) / (13 : Rat)) = N3.frac (5441036569032793441579281616074952421164872495068088434581093310160026179303467610817644304265179877582312857886323755548595396136429337) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((27451997918544818545261283110194528933289072232151400437731440967372879393189037518025160689657760631454446588301544156853027744876709 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5441036569032793441579281616074952421164872495068088434581093310160026179303467610817644304265179877582312857886323755548595396136429337 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanH0) - ((q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanP6) / (13 : Rat))) = N3.frac (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((27451997918544818545261283110194528933289072232151400437731440967372879393189037518025160689657760631454446588301544156853027744876709 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5441036569032793441579281616074952421164872495068088434581093310160026179303467610817644304265179877582312857886323755548595396136429337 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (431436578088566555347809028793395559126778767647984963494989845732281748096285057851483268361601498339293328347690903466463262314538558583584407596079996406937 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanH0) + ((q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanP6) / (13 : Rat))) = N3.frac (431436578088566555347809028793395559126778767647984963494989845732281748096285057851483268361601498339293328347690903466463262314538558583584407596079996406937) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((13809446909 : Int) * 1099511627776 - (27618893817 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082F03AtanUp - q11EdgeS005G038082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((431436578088566555347809028793395559126778767647984963494989845732281748096285057851483268361601498339293328347690903466463262314538558583584407596079996406937 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanH0) + ((q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G038082F03AtanUp - q11EdgeS005G038082F03AtanDown)) = N3.frac (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G038082F03AtanSeries.lo = N3.frac (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cce297ce4746411
  have hBridge52 : q11EdgeS005G038082F03AtanSeries.hi = N3.frac (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa6469b6d1789e9e
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanH0) - ((q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanP6) / (13 : Rat))) = q11EdgeS005G038082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanH0) + ((q11EdgeS005G038082F03AtanDown * q11EdgeS005G038082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G038082F03AtanUp - q11EdgeS005G038082F03AtanDown)) = q11EdgeS005G038082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2c5a2bef03f7dd81 : q11EdgeS005G038082F03AtanShifted.lo = N3.frac (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbd22c4d67316b34 : q11EdgeS005G038082F03AtanShifted.hi = N3.frac (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanShifted_exact : atanS q11EdgeS005G038082F03AtanReduced = q11EdgeS005G038082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082F03AtanReduced q11EdgeS005G038082F03AtanRatio q11EdgeS005G038082F03AtanIndex q11EdgeS005G038082F03AtanSeries q11EdgeS005G038082F03AtanShifted
    q11EdgeS005G038082F03AtanIndex_exact q11EdgeS005G038082F03AtanRatio_exact q11EdgeS005G038082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F03AtanSeries.lo = N3.frac (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cce297ce4746411
  have hBridge5 : q11EdgeS005G038082F03AtanSeries.hi = N3.frac (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa6469b6d1789e9e
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G038082F03AtanSeries.lo) = N3.frac (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G038082F03AtanSeries.hi) = N3.frac (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G038082F03AtanShifted.lo = N3.frac (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c5a2bef03f7dd81
  have hBridge17 : q11EdgeS005G038082F03AtanShifted.hi = N3.frac (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbd22c4d67316b34
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G038082F03AtanSeries.lo) = q11EdgeS005G038082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G038082F03AtanSeries.hi) = q11EdgeS005G038082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G038082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3397dc9273e076df : q11EdgeS005G038082F03AtanPositive.lo = N3.frac (506468177625198835005980789163637662345833942281808912380740144883578990496637316407561260105855386779062062250783995581589745365015385808773590170301097505488152889528374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1781a186466d963c : q11EdgeS005G038082F03AtanPositive.hi = N3.frac (506468177625496845862311983469030965246984490796235246374640805238656650439504607885426007270944592968376826100685491942657601984744429590936003675813897482334367804403263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F03AtanPositive_exact : atanP q11EdgeS005G038082F03AtanMagnitude = q11EdgeS005G038082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082F03AtanMagnitude q11EdgeS005G038082F03AtanReduced q11EdgeS005G038082F03AtanShifted q11EdgeS005G038082F03AtanPositive
    q11EdgeS005G038082F03AtanReduced_exact q11EdgeS005G038082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F03AtanMagnitude = N3.frac (3093937992178583093169861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77717363531425000000000 < (3093937992178583093169861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082F03AtanShifted.lo = N3.frac (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c5a2bef03f7dd81
  have hBridge24 : q11EdgeS005G038082F03AtanShifted.hi = N3.frac (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbd22c4d67316b34
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (431436578104190906842140569911460453261893565008256697199028026342331828679210043404276195290303630385126105663345837256725902462130275701859245464037978737817 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506468177625198835005980789163637662345833942281808912380740144883578990496637316407561260105855386779062062250783995581589745365015385808773590170301097505488152889528374923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082F03AtanShifted.hi) = N3.frac (506468177625198835005980789163637662345833942281808912380740144883578990496637316407561260105855386779062062250783995581589745365015385808773590170301097505488152889528374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (431436578088566555343619430635240308176762720803607250130692893911079320001657616002660048203537828278963742233406714960724881413966089291811989141054945817447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (506468177625496845862311983469030965246984490796235246374640805238656650439504607885426007270944592968376826100685491942657601984744429590936003675813897482334367804403263861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082F03AtanShifted.lo) = N3.frac (506468177625496845862311983469030965246984490796235246374640805238656650439504607885426007270944592968376826100685491942657601984744429590936003675813897482334367804403263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082F03AtanPositive.lo = N3.frac (506468177625198835005980789163637662345833942281808912380740144883578990496637316407561260105855386779062062250783995581589745365015385808773590170301097505488152889528374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3397dc9273e076df
  have hBridge46 : q11EdgeS005G038082F03AtanPositive.hi = N3.frac (506468177625496845862311983469030965246984490796235246374640805238656650439504607885426007270944592968376826100685491942657601984744429590936003675813897482334367804403263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1781a186466d963c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (506468177625198835005980789163637662345833942281808912380740144883578990496637316407561260105855386779062062250783995581589745365015385808773590170301097505488152889528374923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506468177625198835005980789163637662345833942281808912380740144883578990496637316407561260105855386779062062250783995581589745365015385808773590170301097505488152889528374923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082F03AtanShifted.hi) = q11EdgeS005G038082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (506468177625496845862311983469030965246984490796235246374640805238656650439504607885426007270944592968376826100685491942657601984744429590936003675813897482334367804403263861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (506468177625496845862311983469030965246984490796235246374640805238656650439504607885426007270944592968376826100685491942657601984744429590936003675813897482334367804403263861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082F03AtanShifted.lo) = q11EdgeS005G038082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082F03AtanValue_exact : atanI q11EdgeS005G038082F03AtanArgument = q11EdgeS005G038082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082F03AtanArgument q11EdgeS005G038082F03AtanMagnitude q11EdgeS005G038082F03AtanPositive q11EdgeS005G038082F03AtanValue
    q11EdgeS005G038082F03AtanMagnitude_exact q11EdgeS005G038082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F03AtanArgument = N3.frac (3093937992178583093169861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 77717363531425000000000 ≤ (3093937992178583093169861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G038082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082F03AtanPositive.lo = N3.frac (506468177625198835005980789163637662345833942281808912380740144883578990496637316407561260105855386779062062250783995581589745365015385808773590170301097505488152889528374923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3397dc9273e076df
  have hBridge10 : q11EdgeS005G038082F03AtanPositive.hi = N3.frac (506468177625496845862311983469030965246984490796235246374640805238656650439504607885426007270944592968376826100685491942657601984744429590936003675813897482334367804403263861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1781a186466d963c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1699495739116 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (506468177625198835005980789163637662345833942281808912380740144883578990496637316407561260105855386779062062250783995581589745365015385808773590170301097505488152889528374923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 185873181484480118774775934745214444527303118896757316386348874547306864095014326113734870781267224076327450682470285364082481786247116639869027088487315448901416527748661248 rfl
  have hInt13 : (506468177625198835005980789163637662345833942281808912380740144883578990496637316407561260105855386779062062250783995581589745365015385808773590170301097505488152889528374923 : Int) * 1099511627776 < ((1699495739116 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141793218365923682413544353907228230609582749912153469040928591399116128925093596830080465460555782054476306398698477743940165593996011204769158523209222151098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS005G038082F03AtanPositive.lo) = N3.frac (1699495739116) 1099511627776 := root129_rdn_cert (1699495739116 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1699495739118 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (506468177625496845862311983469030965246984490796235246374640805238656650439504607885426007270944592968376826100685491942657601984744429590936003675813897482334367804403263861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 185873183373707443675587774825834589722574358561804853611819439275890684650227231423834032000614236579758494817161187805717799395370815446415893622467649727319828135344603135 rfl
  have hInt17 : (506468177625496845862311983469030965246984490796235246374640805238656650439504607885426007270944592968376826100685491942657601984744429590936003675813897482334367804403263861 : Int) * 1099511627776 ≤ (1699495739118 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 141793216476696357512732513826608085414311510247105931815458026670532308369880691519981304241208769551045262264007575302304847984872312398222291989228887872680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS005G038082F03AtanPositive.hi) = N3.frac (1699495739118) 1099511627776 := root129_rup_cert (1699495739118 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G038082F03AtanValue.lo = N3.frac (424873934779) (274877906944) := by simp only [q11EdgeS005G038082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G038082F03AtanValue.hi = N3.frac (849747869559) (549755813888) := by simp only [q11EdgeS005G038082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1699495739116 : Int) * 274877906944 = (424873934779 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G038082F03AtanPositive.lo) = q11EdgeS005G038082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1699495739118 : Int) * 549755813888 = (849747869559 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G038082F03AtanPositive.hi) = q11EdgeS005G038082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G038082F03 : EV := ⟨⟨((918330727999 : Rat) / 1099511627776), ((918330729043 : Rat) / 1099511627776)⟩, ⟨((2661366733371 : Rat) / 2199023255552), ((2661366733993 : Rat) / 2199023255552)⟩, ⟨((424873934779 : Rat) / 274877906944), ((849747869559 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G038082F03AtU_exact : edge q11EdgeS005G038082F03U q11EdgeS005G038082Y = q11EdgeS005G038082F03 := by
  refine q11Edge082_exact q11EdgeS005G038082F03U q11EdgeS005G038082Y q11EdgeS005G038082F03LogArgument q11EdgeS005G038082F03AtanArgument q11EdgeS005G038082F03LogValue q11EdgeS005G038082F03AtanValue q11EdgeS005G038082F03
    q11EdgeS005G038082F03LogArgument_exact q11EdgeS005G038082F03AtanArgument_exact q11EdgeS005G038082F03LogValue_exact q11EdgeS005G038082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F03U = N3.frac (3093937992178583093169861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (922664708991158604445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 922664708991158604445000 ≤ (3093937992178583093169861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G038082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082F03LogValue.lo = N3.frac (2661366733371) (1099511627776) := by simp only [q11EdgeS005G038082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082F03LogValue.hi = N3.frac (2661366733993) (1099511627776) := by simp only [q11EdgeS005G038082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2661366733371 : Int) * (2199023255552 : Int) = (2661366733371 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.lo) = N3.frac (2661366733371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2661366733993 : Int) * (2199023255552 : Int) = (2661366733993 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.hi) = N3.frac (2661366733993) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082F03AtanValue.lo = N3.frac (424873934779) (274877906944) := by simp only [q11EdgeS005G038082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082F03AtanValue.hi = N3.frac (849747869559) (549755813888) := by simp only [q11EdgeS005G038082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2661366733371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (462343477819 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.lo) - (1 : Rat)) = N3.frac (462343477819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3093937992178583093169861 : Int) * (462343477819 : Int) * (2028961152148676279931020918128640000 : Int) = (1430462051460180127823828039652813159 : Int) * 922664708991158604445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.lo) - (1 : Rat))) = N3.frac (1430462051460180127823828039652813159) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (424873934779 : Int) * (792562950058076671848055046144 : Int) = (103187756388270308021656484375 : Int) * 184532941798231720889 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082F03AtanValue.lo) = N3.frac (103187756388270308021656484375) (792562950058076671848055046144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1430462051460180127823828039652813159 : Int) * 792562950058076671848055046144 + (103187756388270308021656484375 : Int) * 2028961152148676279931020918128640000) * (2028961152148676279931020918128640000 : Int) = (1694622707814152116359268639652813159 : Int) * 2028961152148676279931020918128640000 * 792562950058076671848055046144 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F03AtanValue.lo)) = N3.frac (1694622707814152116359268639652813159) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2661366733993 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (462343478441 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.hi) - (1 : Rat)) = N3.frac (462343478441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (156073934780667406148540070625280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (3093937992178583093169861 : Int) * (462343478441 : Int) * (156073934780667406148540070625280000 : Int) = (110035542568046889150685132584958977 : Int) * 922664708991158604445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.hi) - (1 : Rat))) = N3.frac (110035542568046889150685132584958977) (156073934780667406148540070625280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (849747869559 : Int) * (1585125900116153343696110092288 : Int) = (206375512776783482804348671875 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082F03AtanValue.hi) = N3.frac (206375512776783482804348671875) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (156073934780667406148540070625280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((110035542568046889150685132584958977 : Int) * 1585125900116153343696110092288 + (206375512776783482804348671875 : Int) * 156073934780667406148540070625280000) * (2028961152148676279931020918128640000 : Int) = (1694622709738892416948473023604466701 : Int) * 156073934780667406148540070625280000 * 1585125900116153343696110092288 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F03AtanValue.hi)) = N3.frac (1694622709738892416948473023604466701) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2028961152148676279931020918128640000 : Nat) := by decide +kernel
  have hInt79 : (918330727999 : Int) * 2028961152148676279931020918128640000 ≤ (1694622707814152116359268639652813159 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1694622707814152116359268639652813159 : Int) * 1099511627776 < ((918330727999 : Int)+1) * 2028961152148676279931020918128640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F03AtanValue.lo))) = N3.frac (918330727999) 1099511627776 := root129_rdn_cert (918330727999 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2028961152148676279931020918128640000 : Nat) := by decide +kernel
  have hInt83 : ((918330729043 : Int)-1) * 2028961152148676279931020918128640000 < (1694622709738892416948473023604466701 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1694622709738892416948473023604466701 : Int) * 1099511627776 ≤ (918330729043 : Int) * 2028961152148676279931020918128640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F03AtanValue.hi))) = N3.frac (918330729043) 1099511627776 := root129_rup_cert (918330729043 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082F03.g.lo = N3.frac (918330727999) (1099511627776) := by simp only [q11EdgeS005G038082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (918330727999 : Int) * 1099511627776 = (918330727999 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F03AtanValue.lo))) = q11EdgeS005G038082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082F03.g.hi = N3.frac (918330729043) (1099511627776) := by simp only [q11EdgeS005G038082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (918330729043 : Int) * 1099511627776 = (918330729043 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F03AtanValue.hi))) = q11EdgeS005G038082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082F03.l.lo = N3.frac (2661366733371) (2199023255552) := by simp only [q11EdgeS005G038082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2661366733371 : Int) * 2199023255552 = (2661366733371 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.lo) = q11EdgeS005G038082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082F03.l.hi = N3.frac (2661366733993) (2199023255552) := by simp only [q11EdgeS005G038082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2661366733993 : Int) * 2199023255552 = (2661366733993 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F03LogValue.hi) = q11EdgeS005G038082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082F03.a.lo = N3.frac (424873934779) (274877906944) := by simp only [q11EdgeS005G038082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (424873934779 : Int) * 274877906944 = (424873934779 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082F03AtanValue.lo = q11EdgeS005G038082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082F03.a.hi = N3.frac (849747869559) (549755813888) := by simp only [q11EdgeS005G038082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (849747869559 : Int) * 549755813888 = (849747869559 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082F03AtanValue.hi = q11EdgeS005G038082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082F03_exact : edge (q11EdgeS005G038082X + frequencyEdge 3) q11EdgeS005G038082Y = q11EdgeS005G038082F03 := by
  rw [q11EdgeS005G038082F03U_exact]
  exact q11EdgeS005G038082F03AtU_exact

end Li2Lean.P0.Q11Data
end
