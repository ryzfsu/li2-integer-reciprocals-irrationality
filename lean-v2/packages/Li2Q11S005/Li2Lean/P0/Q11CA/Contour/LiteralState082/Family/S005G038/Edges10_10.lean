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

def q11EdgeS005G038082F01U : Rat := ((1248608574196265884279861 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082F01LogArgument : Rat := ((1565063360150707676376535348213583789202570179321 : Rat) / 851310165217739393686262233285359973758025000000)
def q11EdgeS005G038082F01AtanArgument : Rat := ((1248608574196265884279861 : Rat) / 77717363531425000000000)
theorem q11EdgeS005G038082F01U_exact : q11EdgeS005G038082X + frequencyEdge 1 = q11EdgeS005G038082F01U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 2 + (3 : Int) * 922664708991158604445000) * (922664708991158604445000 : Int) = (1248608574196265884279861 : Int) * 922664708991158604445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X + frequencyEdge 1) = N3.frac (1248608574196265884279861) (922664708991158604445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082F01U = N3.frac (1248608574196265884279861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1248608574196265884279861 : Int) * 922664708991158604445000 = (1248608574196265884279861 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X + frequencyEdge 1) = q11EdgeS005G038082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082F01LogArgument_exact : q11EdgeS005G038082F01U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082F01LogArgument := by
  have hBridge1 : q11EdgeS005G038082F01U = N3.frac (1248608574196265884279861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1248608574196265884279861 : Int) * (1248608574196265884279861 : Int) * (851310165217739393686262233285359973758025000000 : Int) = (1559023371556432007829572817588583789202570179321 : Int) * 922664708991158604445000 * 922664708991158604445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F01U * q11EdgeS005G038082F01U) = N3.frac (1559023371556432007829572817588583789202570179321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01U ^ 2) = (q11EdgeS005G038082F01U * q11EdgeS005G038082F01U) := pow_two q11EdgeS005G038082F01U
  have hBridge8 : (q11EdgeS005G038082F01U ^ 2) = N3.frac (1559023371556432007829572817588583789202570179321) (851310165217739393686262233285359973758025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1559023371556432007829572817588583789202570179321 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 851310165217739393686262233285359973758025000000) * (851310165217739393686262233285359973758025000000 : Int) = (1565063360150707676376535348213583789202570179321 : Int) * 851310165217739393686262233285359973758025000000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082F01U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (1565063360150707676376535348213583789202570179321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082F01LogArgument = N3.frac (1565063360150707676376535348213583789202570179321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1565063360150707676376535348213583789202570179321 : Int) * 851310165217739393686262233285359973758025000000 = (1565063360150707676376535348213583789202570179321 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082F01U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082F01AtanArgument_exact : q11EdgeS005G038082F01U / q11EdgeS005G038082Y = q11EdgeS005G038082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G038082F01U = N3.frac (1248608574196265884279861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1248608574196265884279861 : Int) * 184532941798231720889 * (77717363531425000000000 : Int) = (1248608574196265884279861 : Int) * 922664708991158604445000 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F01U / q11EdgeS005G038082Y) = N3.frac (1248608574196265884279861) (77717363531425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082F01AtanArgument = N3.frac (1248608574196265884279861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1248608574196265884279861 : Int) * 77717363531425000000000 = (1248608574196265884279861 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082F01U / q11EdgeS005G038082Y) = q11EdgeS005G038082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082F01LogK : Int := 1
def q11EdgeS005G038082F01LogDown : Rat := ((1010680615009 : Rat) / 1099511627776)
def q11EdgeS005G038082F01LogUp : Rat := ((505340307505 : Rat) / 549755813888)
def q11EdgeS005G038082F01LogY : Rat := ((-88831012767 : Rat) / 2110192242785)
theorem q11EdgeS005G038082F01LogK_exact : logRed q11EdgeS005G038082F01LogArgument = q11EdgeS005G038082F01LogK := by
  have hBridge1 : q11EdgeS005G038082F01LogArgument = N3.frac (1565063360150707676376535348213583789202570179321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (851310165217739393686262233285359973758025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (298506345131413953038129716685903528911078475081 : Int) * 1565063360150707676376535348213583789202570179321 + (-548779237727282044213341969746696015149328166936 : Int) * 851310165217739393686262233285359973758025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082F01LogArgument.num = (1565063360150707676376535348213583789202570179321 : Int) ∧ q11EdgeS005G038082F01LogArgument.den = (851310165217739393686262233285359973758025000000 : Nat) := N3.canonical hInt2 (298506345131413953038129716685903528911078475081) (-548779237727282044213341969746696015149328166936) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 160 ≤ 1565063360150707676376535348213583789202570179321 := by decide +kernel
  have hInt6 : (1565063360150707676376535348213583789202570179321 : Nat) < 2 ^ (160 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1565063360150707676376535348213583789202570179321 = 160 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 159 ≤ 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hInt9 : (851310165217739393686262233285359973758025000000 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 851310165217739393686262233285359973758025000000 = 159 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1702620330435478787372524466570719947516050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1565063360150707676376535348213583789202570179321 : Int) * 1 * (1702620330435478787372524466570719947516050000000 : Int) = (1565063360150707676376535348213583789202570179321 : Int) * 851310165217739393686262233285359973758025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082F01LogArgument / pow2z (1 : Int)) = N3.frac (1565063360150707676376535348213583789202570179321) (1702620330435478787372524466570719947516050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1702620330435478787372524466570719947516050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1565063360150707676376535348213583789202570179321 : Int) * 3 ≤ (4 : Int) * 1702620330435478787372524466570719947516050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G038082F01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1702620330435478787372524466570719947516050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1702620330435478787372524466570719947516050000000 ≤ (1565063360150707676376535348213583789202570179321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G038082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (160 : Int) - 159 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1565063360150707676376535348213583789202570179321 : Int) - (Nat.log2 851310165217739393686262233285359973758025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G038082F01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G038082F01LogDown_exact : rdn (q11EdgeS005G038082F01LogArgument / pow2z q11EdgeS005G038082F01LogK) = q11EdgeS005G038082F01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G038082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G038082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F01LogArgument = N3.frac (1565063360150707676376535348213583789202570179321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1702620330435478787372524466570719947516050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1565063360150707676376535348213583789202570179321 : Int) * 1 * (1702620330435478787372524466570719947516050000000 : Int) = (1565063360150707676376535348213583789202570179321 : Int) * 851310165217739393686262233285359973758025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F01LogArgument / pow2z q11EdgeS005G038082F01LogK) = N3.frac (1565063360150707676376535348213583789202570179321) (1702620330435478787372524466570719947516050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1702620330435478787372524466570719947516050000000 : Nat) := by decide +kernel
  have hInt17 : (1010680615009 : Int) * 1702620330435478787372524466570719947516050000000 ≤ (1565063360150707676376535348213583789202570179321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1565063360150707676376535348213583789202570179321 : Int) * 1099511627776 < ((1010680615009 : Int)+1) * 1702620330435478787372524466570719947516050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G038082F01LogArgument / pow2z q11EdgeS005G038082F01LogK)) = N3.frac (1010680615009) 1099511627776 := root129_rdn_cert (1010680615009 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082F01LogDown = N3.frac (1010680615009) (1099511627776) := by simp only [q11EdgeS005G038082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1010680615009 : Int) * 1099511627776 = (1010680615009 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G038082F01LogArgument / pow2z q11EdgeS005G038082F01LogK)) = q11EdgeS005G038082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082F01LogUp_exact : rup (q11EdgeS005G038082F01LogArgument / pow2z q11EdgeS005G038082F01LogK) = q11EdgeS005G038082F01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G038082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G038082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F01LogArgument = N3.frac (1565063360150707676376535348213583789202570179321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1702620330435478787372524466570719947516050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1565063360150707676376535348213583789202570179321 : Int) * 1 * (1702620330435478787372524466570719947516050000000 : Int) = (1565063360150707676376535348213583789202570179321 : Int) * 851310165217739393686262233285359973758025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F01LogArgument / pow2z q11EdgeS005G038082F01LogK) = N3.frac (1565063360150707676376535348213583789202570179321) (1702620330435478787372524466570719947516050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1702620330435478787372524466570719947516050000000 : Nat) := by decide +kernel
  have hInt17 : ((1010680615010 : Int)-1) * 1702620330435478787372524466570719947516050000000 < (1565063360150707676376535348213583789202570179321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1565063360150707676376535348213583789202570179321 : Int) * 1099511627776 ≤ (1010680615010 : Int) * 1702620330435478787372524466570719947516050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G038082F01LogArgument / pow2z q11EdgeS005G038082F01LogK)) = N3.frac (1010680615010) 1099511627776 := root129_rup_cert (1010680615010 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082F01LogUp = N3.frac (505340307505) (549755813888) := by simp only [q11EdgeS005G038082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1010680615010 : Int) * 549755813888 = (505340307505 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G038082F01LogArgument / pow2z q11EdgeS005G038082F01LogK)) = q11EdgeS005G038082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082F01LogY_exact : logCoordinate q11EdgeS005G038082F01LogDown = q11EdgeS005G038082F01LogY := by
  have hBridge1 : q11EdgeS005G038082F01LogDown = N3.frac (1010680615009) (1099511627776) := by simp only [q11EdgeS005G038082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1010680615009 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-88831012767 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082F01LogDown - (1 : Rat)) = N3.frac (-88831012767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1010680615009 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2110192242785 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082F01LogDown + (1 : Rat)) = N3.frac (2110192242785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-88831012767 : Int) * 1099511627776 * (2110192242785 : Int) = (-88831012767 : Int) * 1099511627776 * (2110192242785 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082F01LogDown - (1 : Rat)) / (q11EdgeS005G038082F01LogDown + (1 : Rat))) = N3.frac (-88831012767) (2110192242785) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082F01LogDown = ((q11EdgeS005G038082F01LogDown - (1 : Rat)) / (q11EdgeS005G038082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082F01LogDown = N3.frac (-88831012767) (2110192242785) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-88831012767 : Int) * 2110192242785 = (-88831012767 : Int) * 2110192242785 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082F01LogDown = q11EdgeS005G038082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082F01LogH0 : Rat := ((19269464262249872179523782423638740925716463258393015748727718654267647375407311453115427416400439942157437362580164117230724 : Rat) / 19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875)
def q11EdgeS005G038082F01LogH1 : Rat := ((4329432439426684941249539885737518833673461825899729476644239228732907751969593013683830003621622123 : Rat) / 12974484678668369975015028539902345460527495636105054815246513490872191697462824721375959245325390625)
def q11EdgeS005G038082F01LogH2 : Rat := ((194493433913842946859244047416739657586926465510630202989876748310349965344 : Rat) / 971236104513520122261277699865619738943013571816607785201372842459792796875)
def q11EdgeS005G038082F01LogH3 : Rat := ((218413668023342556909591370671514531225434686865847 : Rat) / 1526788267551884158606275606282838288624944341298125)
def q11EdgeS005G038082F01LogH4 : Rat := ((49053042856072770483085076 : Rat) / 440838218849488850071066275)
def q11EdgeS005G038082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082F01LogP1 : Rat := ((7890948829210916996289 : Rat) / 4452911301509988384556225)
def q11EdgeS005G038082F01LogP2 : Rat := ((62267073425225141690810249770485574039771521 : Rat) / 19828419059115378683198384497179718034090186250625)
def q11EdgeS005G038082F01LogP3 : Rat := ((491346290143170534981013322216600783866772551983973433633164885569 : Rat) / 88294191319410920205570699987783612631183051983327980472852076587253890625)
def q11EdgeS005G038082F01LogP4 : Rat := ((3877188432942379059010471629183770171381409309872299350311942453633700374657881882653441 : Rat) / 393166202383889999242879652724313498803863504124395600462015560329460354468570446102301795312890625)
def q11EdgeS005G038082F01LogP5 : Rat := ((30594695525556775998495464490385536416291954143442800299295408902349875843828915054031540054458805148870080449 : Rat) / 1750734225966987114385366128667667648718798353577930836389146734666826207506823787575298572723512082694625805310412587890625)
def q11EdgeS005G038082F01LogP6 : Rat := ((241421176837456722420970034710152302496177829530815987501419039687484185986928830448683126741800371286370774655659949071604864453761 : Rat) / 7795864220748738694256173244019580779198595531924715086225296708077912807032271296774979542598466160105786634904004113722593987083507054199462890625)
theorem q11EdgeS005G038082F01LogH6_exact : hsum (q11EdgeS005G038082F01LogY ^ 2) 6 0 = q11EdgeS005G038082F01LogH6 := by
  have hBridge1 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge8 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082F01LogH5_exact : hsum (q11EdgeS005G038082F01LogY ^ 2) 5 1 = q11EdgeS005G038082F01LogH5 := by
  have hBridge1 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge8 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7890948829210916996289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4452911301509988384556225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH6)) = q11EdgeS005G038082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F01LogY ^ 2) 5 0 q11EdgeS005G038082F01LogH6 q11EdgeS005G038082F01LogH5 q11EdgeS005G038082F01LogH6_exact hBridge32
theorem q11EdgeS005G038082F01LogH4_exact : hsum (q11EdgeS005G038082F01LogY ^ 2) 4 2 = q11EdgeS005G038082F01LogH4 := by
  have hBridge1 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge8 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F01LogH4 = N3.frac (49053042856072770483085076) (440838218849488850071066275) := by simp only [q11EdgeS005G038082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48982024316609872230118475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7890948829210916996289 : Int) * (1 : Int) * (48982024316609872230118475 : Int) = (7890948829210916996289 : Int) * 4452911301509988384556225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH5) = N3.frac (7890948829210916996289) (48982024316609872230118475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48982024316609872230118475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (440838218849488850071066275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48982024316609872230118475 + (7890948829210916996289 : Int) * 9) * (440838218849488850071066275 : Int) = (49053042856072770483085076 : Int) * 9 * 48982024316609872230118475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH5)) = N3.frac (49053042856072770483085076) (440838218849488850071066275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (440838218849488850071066275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (440838218849488850071066275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49053042856072770483085076 : Int) * 440838218849488850071066275 = (49053042856072770483085076 : Int) * 440838218849488850071066275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH5)) = q11EdgeS005G038082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F01LogY ^ 2) 4 1 q11EdgeS005G038082F01LogH5 q11EdgeS005G038082F01LogH4 q11EdgeS005G038082F01LogH5_exact hBridge32
theorem q11EdgeS005G038082F01LogH3_exact : hsum (q11EdgeS005G038082F01LogY ^ 2) 3 3 = q11EdgeS005G038082F01LogH3 := by
  have hBridge1 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge8 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F01LogH3 = N3.frac (218413668023342556909591370671514531225434686865847) (1526788267551884158606275606282838288624944341298125) := by simp only [q11EdgeS005G038082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F01LogH4 = N3.frac (49053042856072770483085076) (440838218849488850071066275) := by simp only [q11EdgeS005G038082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (440838218849488850071066275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (218112609650269165515182229468976898374992048756875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7890948829210916996289 : Int) * (49053042856072770483085076 : Int) * (218112609650269165515182229468976898374992048756875 : Int) = (43008339010484484915591600362518978634662586996 : Int) * 4452911301509988384556225 * 440838218849488850071066275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH4) = N3.frac (43008339010484484915591600362518978634662586996) (218112609650269165515182229468976898374992048756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (218112609650269165515182229468976898374992048756875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1526788267551884158606275606282838288624944341298125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 218112609650269165515182229468976898374992048756875 + (43008339010484484915591600362518978634662586996 : Int) * 7) * (1526788267551884158606275606282838288624944341298125 : Int) = (218413668023342556909591370671514531225434686865847 : Int) * 7 * 218112609650269165515182229468976898374992048756875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH4)) = N3.frac (218413668023342556909591370671514531225434686865847) (1526788267551884158606275606282838288624944341298125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1526788267551884158606275606282838288624944341298125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1526788267551884158606275606282838288624944341298125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (218413668023342556909591370671514531225434686865847 : Int) * 1526788267551884158606275606282838288624944341298125 = (218413668023342556909591370671514531225434686865847 : Int) * 1526788267551884158606275606282838288624944341298125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH4)) = q11EdgeS005G038082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F01LogY ^ 2) 3 2 q11EdgeS005G038082F01LogH4 q11EdgeS005G038082F01LogH3 q11EdgeS005G038082F01LogH4_exact hBridge32
theorem q11EdgeS005G038082F01LogH2_exact : hsum (q11EdgeS005G038082F01LogY ^ 2) 2 4 = q11EdgeS005G038082F01LogH2 := by
  have hBridge1 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge8 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F01LogH2 = N3.frac (194493433913842946859244047416739657586926465510630202989876748310349965344) (971236104513520122261277699865619738943013571816607785201372842459792796875) := by simp only [q11EdgeS005G038082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F01LogH3 = N3.frac (218413668023342556909591370671514531225434686865847) (1526788267551884158606275606282838288624944341298125) := by simp only [q11EdgeS005G038082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1526788267551884158606275606282838288624944341298125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (971236104513520122261277699865619738943013571816607785201372842459792796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7890948829210916996289 : Int) * (218413668023342556909591370671514531225434686865847 : Int) * (971236104513520122261277699865619738943013571816607785201372842459792796875 : Int) = (246213011138922406988507443615709798323751147308645949602179818391405969 : Int) * 4452911301509988384556225 * 1526788267551884158606275606282838288624944341298125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH3) = N3.frac (246213011138922406988507443615709798323751147308645949602179818391405969) (971236104513520122261277699865619738943013571816607785201372842459792796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (971236104513520122261277699865619738943013571816607785201372842459792796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (971236104513520122261277699865619738943013571816607785201372842459792796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 971236104513520122261277699865619738943013571816607785201372842459792796875 + (246213011138922406988507443615709798323751147308645949602179818391405969 : Int) * 5) * (971236104513520122261277699865619738943013571816607785201372842459792796875 : Int) = (194493433913842946859244047416739657586926465510630202989876748310349965344 : Int) * 5 * 971236104513520122261277699865619738943013571816607785201372842459792796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH3)) = N3.frac (194493433913842946859244047416739657586926465510630202989876748310349965344) (971236104513520122261277699865619738943013571816607785201372842459792796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (971236104513520122261277699865619738943013571816607785201372842459792796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (971236104513520122261277699865619738943013571816607785201372842459792796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (194493433913842946859244047416739657586926465510630202989876748310349965344 : Int) * 971236104513520122261277699865619738943013571816607785201372842459792796875 = (194493433913842946859244047416739657586926465510630202989876748310349965344 : Int) * 971236104513520122261277699865619738943013571816607785201372842459792796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH3)) = q11EdgeS005G038082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F01LogY ^ 2) 2 3 q11EdgeS005G038082F01LogH3 q11EdgeS005G038082F01LogH2 q11EdgeS005G038082F01LogH3_exact hBridge32
theorem q11EdgeS005G038082F01LogH1_exact : hsum (q11EdgeS005G038082F01LogY ^ 2) 1 5 = q11EdgeS005G038082F01LogH1 := by
  have hBridge1 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge8 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F01LogH1 = N3.frac (4329432439426684941249539885737518833673461825899729476644239228732907751969593013683830003621622123) (12974484678668369975015028539902345460527495636105054815246513490872191697462824721375959245325390625) := by simp only [q11EdgeS005G038082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F01LogH2 = N3.frac (194493433913842946859244047416739657586926465510630202989876748310349965344) (971236104513520122261277699865619738943013571816607785201372842459792796875) := by simp only [q11EdgeS005G038082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (971236104513520122261277699865619738943013571816607785201372842459792796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4324828226222789991671676179967448486842498545368351605082171163624063899154274907125319748441796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7890948829210916996289 : Int) * (194493433913842946859244047416739657586926465510630202989876748310349965344 : Int) * (4324828226222789991671676179967448486842498545368351605082171163624063899154274907125319748441796875 : Int) = (1534737734631649859287901923356782276987760177125957187356021702947950938439368852836751726608416 : Int) * 4452911301509988384556225 * 971236104513520122261277699865619738943013571816607785201372842459792796875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH2) = N3.frac (1534737734631649859287901923356782276987760177125957187356021702947950938439368852836751726608416) (4324828226222789991671676179967448486842498545368351605082171163624063899154274907125319748441796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4324828226222789991671676179967448486842498545368351605082171163624063899154274907125319748441796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12974484678668369975015028539902345460527495636105054815246513490872191697462824721375959245325390625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4324828226222789991671676179967448486842498545368351605082171163624063899154274907125319748441796875 + (1534737734631649859287901923356782276987760177125957187356021702947950938439368852836751726608416 : Int) * 3) * (12974484678668369975015028539902345460527495636105054815246513490872191697462824721375959245325390625 : Int) = (4329432439426684941249539885737518833673461825899729476644239228732907751969593013683830003621622123 : Int) * 3 * 4324828226222789991671676179967448486842498545368351605082171163624063899154274907125319748441796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH2)) = N3.frac (4329432439426684941249539885737518833673461825899729476644239228732907751969593013683830003621622123) (12974484678668369975015028539902345460527495636105054815246513490872191697462824721375959245325390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12974484678668369975015028539902345460527495636105054815246513490872191697462824721375959245325390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12974484678668369975015028539902345460527495636105054815246513490872191697462824721375959245325390625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4329432439426684941249539885737518833673461825899729476644239228732907751969593013683830003621622123 : Int) * 12974484678668369975015028539902345460527495636105054815246513490872191697462824721375959245325390625 = (4329432439426684941249539885737518833673461825899729476644239228732907751969593013683830003621622123 : Int) * 12974484678668369975015028539902345460527495636105054815246513490872191697462824721375959245325390625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH2)) = q11EdgeS005G038082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F01LogY ^ 2) 1 4 q11EdgeS005G038082F01LogH2 q11EdgeS005G038082F01LogH1 q11EdgeS005G038082F01LogH2_exact hBridge32
theorem q11EdgeS005G038082F01LogH0_exact : hsum (q11EdgeS005G038082F01LogY ^ 2) 0 6 = q11EdgeS005G038082F01LogH0 := by
  have hBridge1 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge8 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F01LogH0 = N3.frac (19269464262249872179523782423638740925716463258393015748727718654267647375407311453115427416400439942157437362580164117230724) (19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875) := by simp only [q11EdgeS005G038082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F01LogH1 = N3.frac (4329432439426684941249539885737518833673461825899729476644239228732907751969593013683830003621622123) (12974484678668369975015028539902345460527495636105054815246513490872191697462824721375959245325390625) := by simp only [q11EdgeS005G038082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12974484678668369975015028539902345460527495636105054815246513490872191697462824721375959245325390625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7890948829210916996289 : Int) * (4329432439426684941249539885737518833673461825899729476644239228732907751969593013683830003621622123 : Int) * (19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 : Int) = (11387776613013921284755008294396789809681369035776548447104572932559092832249789787143116441807032516553504165625650433849 : Int) * 4452911301509988384556225 * 12974484678668369975015028539902345460527495636105054815246513490872191697462824721375959245325390625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH1) = N3.frac (11387776613013921284755008294396789809681369035776548447104572932559092832249789787143116441807032516553504165625650433849) (19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 + (11387776613013921284755008294396789809681369035776548447104572932559092832249789787143116441807032516553504165625650433849 : Int) * 1) * (19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 : Int) = (19269464262249872179523782423638740925716463258393015748727718654267647375407311453115427416400439942157437362580164117230724 : Int) * 1 * 19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH1)) = N3.frac (19269464262249872179523782423638740925716463258393015748727718654267647375407311453115427416400439942157437362580164117230724) (19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19269464262249872179523782423638740925716463258393015748727718654267647375407311453115427416400439942157437362580164117230724 : Int) * 19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 = (19269464262249872179523782423638740925716463258393015748727718654267647375407311453115427416400439942157437362580164117230724 : Int) * 19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082F01LogY ^ 2) * q11EdgeS005G038082F01LogH1)) = q11EdgeS005G038082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F01LogY ^ 2) 0 5 q11EdgeS005G038082F01LogH1 q11EdgeS005G038082F01LogH0 q11EdgeS005G038082F01LogH1_exact hBridge32
theorem q11EdgeS005G038082F01LogP0_exact : (q11EdgeS005G038082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082F01LogP0 := by
  have hBridge1 : q11EdgeS005G038082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082F01LogP1_exact : (q11EdgeS005G038082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082F01LogP1 := by
  have hBridge1 : q11EdgeS005G038082F01LogP1 = N3.frac (7890948829210916996289) (4452911301509988384556225) := by simp only [q11EdgeS005G038082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge10 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7890948829210916996289 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 1 * 4452911301509988384556225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F01LogP0 * (q11EdgeS005G038082F01LogY ^ 2)) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7890948829210916996289 : Int) * 4452911301509988384556225 = (7890948829210916996289 : Int) * 4452911301509988384556225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F01LogP0 * (q11EdgeS005G038082F01LogY ^ 2)) = q11EdgeS005G038082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F01LogY ^ 2) 0 q11EdgeS005G038082F01LogP0 q11EdgeS005G038082F01LogP1 q11EdgeS005G038082F01LogP0_exact hBridge19
theorem q11EdgeS005G038082F01LogP2_exact : (q11EdgeS005G038082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082F01LogP2 := by
  have hBridge1 : q11EdgeS005G038082F01LogP2 = N3.frac (62267073425225141690810249770485574039771521) (19828419059115378683198384497179718034090186250625) := by simp only [q11EdgeS005G038082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F01LogP1 = N3.frac (7890948829210916996289) (4452911301509988384556225) := by simp only [q11EdgeS005G038082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge10 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge9.trans hBridge8
  have hInt11 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19828419059115378683198384497179718034090186250625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7890948829210916996289 : Int) * (7890948829210916996289 : Int) * (19828419059115378683198384497179718034090186250625 : Int) = (62267073425225141690810249770485574039771521 : Int) * 4452911301509988384556225 * 4452911301509988384556225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F01LogP1 * (q11EdgeS005G038082F01LogY ^ 2)) = N3.frac (62267073425225141690810249770485574039771521) (19828419059115378683198384497179718034090186250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19828419059115378683198384497179718034090186250625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19828419059115378683198384497179718034090186250625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (62267073425225141690810249770485574039771521 : Int) * 19828419059115378683198384497179718034090186250625 = (62267073425225141690810249770485574039771521 : Int) * 19828419059115378683198384497179718034090186250625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F01LogP1 * (q11EdgeS005G038082F01LogY ^ 2)) = q11EdgeS005G038082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F01LogY ^ 2) 1 q11EdgeS005G038082F01LogP1 q11EdgeS005G038082F01LogP2 q11EdgeS005G038082F01LogP1_exact hBridge19
theorem q11EdgeS005G038082F01LogP3_exact : (q11EdgeS005G038082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082F01LogP3 := by
  have hBridge1 : q11EdgeS005G038082F01LogP3 = N3.frac (491346290143170534981013322216600783866772551983973433633164885569) (88294191319410920205570699987783612631183051983327980472852076587253890625) := by simp only [q11EdgeS005G038082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F01LogP2 = N3.frac (62267073425225141690810249770485574039771521) (19828419059115378683198384497179718034090186250625) := by simp only [q11EdgeS005G038082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge10 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge9.trans hBridge8
  have hInt11 : (19828419059115378683198384497179718034090186250625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (88294191319410920205570699987783612631183051983327980472852076587253890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (62267073425225141690810249770485574039771521 : Int) * (7890948829210916996289 : Int) * (88294191319410920205570699987783612631183051983327980472852076587253890625 : Int) = (491346290143170534981013322216600783866772551983973433633164885569 : Int) * 19828419059115378683198384497179718034090186250625 * 4452911301509988384556225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F01LogP2 * (q11EdgeS005G038082F01LogY ^ 2)) = N3.frac (491346290143170534981013322216600783866772551983973433633164885569) (88294191319410920205570699987783612631183051983327980472852076587253890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88294191319410920205570699987783612631183051983327980472852076587253890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (88294191319410920205570699987783612631183051983327980472852076587253890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (491346290143170534981013322216600783866772551983973433633164885569 : Int) * 88294191319410920205570699987783612631183051983327980472852076587253890625 = (491346290143170534981013322216600783866772551983973433633164885569 : Int) * 88294191319410920205570699987783612631183051983327980472852076587253890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F01LogP2 * (q11EdgeS005G038082F01LogY ^ 2)) = q11EdgeS005G038082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F01LogY ^ 2) 2 q11EdgeS005G038082F01LogP2 q11EdgeS005G038082F01LogP3 q11EdgeS005G038082F01LogP2_exact hBridge19
theorem q11EdgeS005G038082F01LogP4_exact : (q11EdgeS005G038082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082F01LogP4 := by
  have hBridge1 : q11EdgeS005G038082F01LogP4 = N3.frac (3877188432942379059010471629183770171381409309872299350311942453633700374657881882653441) (393166202383889999242879652724313498803863504124395600462015560329460354468570446102301795312890625) := by simp only [q11EdgeS005G038082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F01LogP3 = N3.frac (491346290143170534981013322216600783866772551983973433633164885569) (88294191319410920205570699987783612631183051983327980472852076587253890625) := by simp only [q11EdgeS005G038082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge10 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge9.trans hBridge8
  have hInt11 : (88294191319410920205570699987783612631183051983327980472852076587253890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (393166202383889999242879652724313498803863504124395600462015560329460354468570446102301795312890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (491346290143170534981013322216600783866772551983973433633164885569 : Int) * (7890948829210916996289 : Int) * (393166202383889999242879652724313498803863504124395600462015560329460354468570446102301795312890625 : Int) = (3877188432942379059010471629183770171381409309872299350311942453633700374657881882653441 : Int) * 88294191319410920205570699987783612631183051983327980472852076587253890625 * 4452911301509988384556225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F01LogP3 * (q11EdgeS005G038082F01LogY ^ 2)) = N3.frac (3877188432942379059010471629183770171381409309872299350311942453633700374657881882653441) (393166202383889999242879652724313498803863504124395600462015560329460354468570446102301795312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (393166202383889999242879652724313498803863504124395600462015560329460354468570446102301795312890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (393166202383889999242879652724313498803863504124395600462015560329460354468570446102301795312890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3877188432942379059010471629183770171381409309872299350311942453633700374657881882653441 : Int) * 393166202383889999242879652724313498803863504124395600462015560329460354468570446102301795312890625 = (3877188432942379059010471629183770171381409309872299350311942453633700374657881882653441 : Int) * 393166202383889999242879652724313498803863504124395600462015560329460354468570446102301795312890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F01LogP3 * (q11EdgeS005G038082F01LogY ^ 2)) = q11EdgeS005G038082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F01LogY ^ 2) 3 q11EdgeS005G038082F01LogP3 q11EdgeS005G038082F01LogP4 q11EdgeS005G038082F01LogP3_exact hBridge19
theorem q11EdgeS005G038082F01LogP5_exact : (q11EdgeS005G038082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082F01LogP5 := by
  have hBridge1 : q11EdgeS005G038082F01LogP5 = N3.frac (30594695525556775998495464490385536416291954143442800299295408902349875843828915054031540054458805148870080449) (1750734225966987114385366128667667648718798353577930836389146734666826207506823787575298572723512082694625805310412587890625) := by simp only [q11EdgeS005G038082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F01LogP4 = N3.frac (3877188432942379059010471629183770171381409309872299350311942453633700374657881882653441) (393166202383889999242879652724313498803863504124395600462015560329460354468570446102301795312890625) := by simp only [q11EdgeS005G038082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge10 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge9.trans hBridge8
  have hInt11 : (393166202383889999242879652724313498803863504124395600462015560329460354468570446102301795312890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1750734225966987114385366128667667648718798353577930836389146734666826207506823787575298572723512082694625805310412587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3877188432942379059010471629183770171381409309872299350311942453633700374657881882653441 : Int) * (7890948829210916996289 : Int) * (1750734225966987114385366128667667648718798353577930836389146734666826207506823787575298572723512082694625805310412587890625 : Int) = (30594695525556775998495464490385536416291954143442800299295408902349875843828915054031540054458805148870080449 : Int) * 393166202383889999242879652724313498803863504124395600462015560329460354468570446102301795312890625 * 4452911301509988384556225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F01LogP4 * (q11EdgeS005G038082F01LogY ^ 2)) = N3.frac (30594695525556775998495464490385536416291954143442800299295408902349875843828915054031540054458805148870080449) (1750734225966987114385366128667667648718798353577930836389146734666826207506823787575298572723512082694625805310412587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1750734225966987114385366128667667648718798353577930836389146734666826207506823787575298572723512082694625805310412587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1750734225966987114385366128667667648718798353577930836389146734666826207506823787575298572723512082694625805310412587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30594695525556775998495464490385536416291954143442800299295408902349875843828915054031540054458805148870080449 : Int) * 1750734225966987114385366128667667648718798353577930836389146734666826207506823787575298572723512082694625805310412587890625 = (30594695525556775998495464490385536416291954143442800299295408902349875843828915054031540054458805148870080449 : Int) * 1750734225966987114385366128667667648718798353577930836389146734666826207506823787575298572723512082694625805310412587890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F01LogP4 * (q11EdgeS005G038082F01LogY ^ 2)) = q11EdgeS005G038082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F01LogY ^ 2) 4 q11EdgeS005G038082F01LogP4 q11EdgeS005G038082F01LogP5 q11EdgeS005G038082F01LogP4_exact hBridge19
theorem q11EdgeS005G038082F01LogP6_exact : (q11EdgeS005G038082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082F01LogP6 := by
  have hBridge1 : q11EdgeS005G038082F01LogP6 = N3.frac (241421176837456722420970034710152302496177829530815987501419039687484185986928830448683126741800371286370774655659949071604864453761) (7795864220748738694256173244019580779198595531924715086225296708077912807032271296774979542598466160105786634904004113722593987083507054199462890625) := by simp only [q11EdgeS005G038082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F01LogP5 = N3.frac (30594695525556775998495464490385536416291954143442800299295408902349875843828915054031540054458805148870080449) (1750734225966987114385366128667667648718798353577930836389146734666826207506823787575298572723512082694625805310412587890625) := by simp only [q11EdgeS005G038082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge10 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge9.trans hBridge8
  have hInt11 : (1750734225966987114385366128667667648718798353577930836389146734666826207506823787575298572723512082694625805310412587890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7795864220748738694256173244019580779198595531924715086225296708077912807032271296774979542598466160105786634904004113722593987083507054199462890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30594695525556775998495464490385536416291954143442800299295408902349875843828915054031540054458805148870080449 : Int) * (7890948829210916996289 : Int) * (7795864220748738694256173244019580779198595531924715086225296708077912807032271296774979542598466160105786634904004113722593987083507054199462890625 : Int) = (241421176837456722420970034710152302496177829530815987501419039687484185986928830448683126741800371286370774655659949071604864453761 : Int) * 1750734225966987114385366128667667648718798353577930836389146734666826207506823787575298572723512082694625805310412587890625 * 4452911301509988384556225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F01LogP5 * (q11EdgeS005G038082F01LogY ^ 2)) = N3.frac (241421176837456722420970034710152302496177829530815987501419039687484185986928830448683126741800371286370774655659949071604864453761) (7795864220748738694256173244019580779198595531924715086225296708077912807032271296774979542598466160105786634904004113722593987083507054199462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7795864220748738694256173244019580779198595531924715086225296708077912807032271296774979542598466160105786634904004113722593987083507054199462890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7795864220748738694256173244019580779198595531924715086225296708077912807032271296774979542598466160105786634904004113722593987083507054199462890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (241421176837456722420970034710152302496177829530815987501419039687484185986928830448683126741800371286370774655659949071604864453761 : Int) * 7795864220748738694256173244019580779198595531924715086225296708077912807032271296774979542598466160105786634904004113722593987083507054199462890625 = (241421176837456722420970034710152302496177829530815987501419039687484185986928830448683126741800371286370774655659949071604864453761 : Int) * 7795864220748738694256173244019580779198595531924715086225296708077912807032271296774979542598466160105786634904004113722593987083507054199462890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F01LogP5 * (q11EdgeS005G038082F01LogY ^ 2)) = q11EdgeS005G038082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F01LogY ^ 2) 5 q11EdgeS005G038082F01LogP5 q11EdgeS005G038082F01LogP6 q11EdgeS005G038082F01LogP5_exact hBridge19
def q11EdgeS005G038082F01LogPositive : QI := ⟨((669498187345 : Rat) / 1099511627776), ((167374546837 : Rat) / 274877906944)⟩
theorem q11EdgeS005G038082F01LogPositive_exact : logPos q11EdgeS005G038082F01LogArgument q11EdgeS005G038082F01LogK = q11EdgeS005G038082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082F01LogArgument q11EdgeS005G038082F01LogK q11EdgeS005G038082F01LogDown q11EdgeS005G038082F01LogUp q11EdgeS005G038082F01LogY q11EdgeS005G038082F01LogH0 q11EdgeS005G038082F01LogP6 q11EdgeS005G038082F01LogPositive
    q11EdgeS005G038082F01LogDown_exact q11EdgeS005G038082F01LogUp_exact q11EdgeS005G038082F01LogY_exact q11EdgeS005G038082F01LogH0_exact q11EdgeS005G038082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F01LogDown = N3.frac (1010680615009) (1099511627776) := by simp only [q11EdgeS005G038082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082F01LogUp = N3.frac (505340307505) (549755813888) := by simp only [q11EdgeS005G038082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082F01LogY = N3.frac (-88831012767) (2110192242785) := by simp only [q11EdgeS005G038082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082F01LogH0 = N3.frac (19269464262249872179523782423638740925716463258393015748727718654267647375407311453115427416400439942157437362580164117230724) (19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875) := by simp only [q11EdgeS005G038082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082F01LogP6 = N3.frac (241421176837456722420970034710152302496177829530815987501419039687484185986928830448683126741800371286370774655659949071604864453761) (7795864220748738694256173244019580779198595531924715086225296708077912807032271296774979542598466160105786634904004113722593987083507054199462890625) := by simp only [q11EdgeS005G038082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1010680615009 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2110192242785 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-88831012767 : Int) * 1 < (0 : Int) * 2110192242785 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G038082F01LogY) = N3.frac (88831012767) (2110192242785) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-88831012767) (2110192242785))
  have hInt18 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-88831012767 : Int) * (19269464262249872179523782423638740925716463258393015748727718654267647375407311453115427416400439942157437362580164117230724 : Int) * (40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875 : Int) = (-1711726025893168631723395232454383197768124546328396401878864039784033443039860925516841854750929305686204059879361366758677728328653308 : Int) * 2110192242785 * 19258076485636858258239027415344344135906781889357239200280614081335088282575061663328284299958632909640883858414538466796875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogH0) = N3.frac (-1711726025893168631723395232454383197768124546328396401878864039784033443039860925516841854750929305686204059879361366758677728328653308) (40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1711726025893168631723395232454383197768124546328396401878864039784033443039860925516841854750929305686204059879361366758677728328653308 : Int) * (40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875 : Int) = (-3423452051786337263446790464908766395536249092656792803757728079568066886079721851033683709501858611372408119758722733517355456657306616 : Int) * 1 * 40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogH0)) = N3.frac (-3423452051786337263446790464908766395536249092656792803757728079568066886079721851033683709501858611372408119758722733517355456657306616) (40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7795864220748738694256173244019580779198595531924715086225296708077912807032271296774979542598466160105786634904004113722593987083507054199462890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16450772204429117237192346615129188252912562180434294595573883520221008252793103487614174418468350753094556791964758403913146800931701071784533149910347900390625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (88831012767 : Int) * (241421176837456722420970034710152302496177829530815987501419039687484185986928830448683126741800371286370774655659949071604864453761 : Int) * (16450772204429117237192346615129188252912562180434294595573883520221008252793103487614174418468350753094556791964758403913146800931701071784533149910347900390625 : Int) = (21445687641872282793187164301861972327552418743754264605666267145095787415515477432707349169938347894304942496532608964790301511471347872166687 : Int) * 2110192242785 * 7795864220748738694256173244019580779198595531924715086225296708077912807032271296774979542598466160105786634904004113722593987083507054199462890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G038082F01LogY) * q11EdgeS005G038082F01LogP6) = N3.frac (21445687641872282793187164301861972327552418743754264605666267145095787415515477432707349169938347894304942496532608964790301511471347872166687) (16450772204429117237192346615129188252912562180434294595573883520221008252793103487614174418468350753094556791964758403913146800931701071784533149910347900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2110192242785 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-88831012767 : Int) * (-88831012767 : Int) * (4452911301509988384556225 : Int) = (7890948829210916996289 : Int) * 2110192242785 * 2110192242785 := by decide +kernel
  have hBridge37 : (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) = N3.frac (7890948829210916996289) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G038082F01LogY ^ 2) = (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogY) := pow_two q11EdgeS005G038082F01LogY
  have hBridge39 : (q11EdgeS005G038082F01LogY ^ 2) = N3.frac (7890948829210916996289) (4452911301509988384556225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4452911301509988384556225 - (7890948829210916996289 : Int) * 1) * (4452911301509988384556225 : Int) = (4445020352680777467559936 : Int) * 1 * 4452911301509988384556225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G038082F01LogY ^ 2)) = N3.frac (4445020352680777467559936) (4452911301509988384556225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16450772204429117237192346615129188252912562180434294595573883520221008252793103487614174418468350753094556791964758403913146800931701071784533149910347900390625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4452911301509988384556225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (16421619995261569717997619073185152339916184056000085486749401847344857279379358711333004260486292890081513948685226958221442009506941370229312821657600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4445020352680777467559936 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (21445687641872282793187164301861972327552418743754264605666267145095787415515477432707349169938347894304942496532608964790301511471347872166687 : Int) * 4452911301509988384556225 * (16421619995261569717997619073185152339916184056000085486749401847344857279379358711333004260486292890081513948685226958221442009506941370229312821657600000000000 : Int) = (21445687641872282793187164301861972327552418743754264605666267145095787415515477432707349169938347894304942496532608964790301511471347872166687 : Int) * 16450772204429117237192346615129188252912562180434294595573883520221008252793103487614174418468350753094556791964758403913146800931701071784533149910347900390625 * (4445020352680777467559936 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G038082F01LogY) * q11EdgeS005G038082F01LogP6) / ((1 : Rat) - (q11EdgeS005G038082F01LogY ^ 2))) = N3.frac (21445687641872282793187164301861972327552418743754264605666267145095787415515477432707349169938347894304942496532608964790301511471347872166687) (16421619995261569717997619073185152339916184056000085486749401847344857279379358711333004260486292890081513948685226958221442009506941370229312821657600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (16421619995261569717997619073185152339916184056000085486749401847344857279379358711333004260486292890081513948685226958221442009506941370229312821657600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (8210809997630784858998809536592576169958092028000042743374700923672428639689679355666502130243146445040756974342613479110721004753470685114656410828800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (21445687641872282793187164301861972327552418743754264605666267145095787415515477432707349169938347894304942496532608964790301511471347872166687 : Int) * (8210809997630784858998809536592576169958092028000042743374700923672428639689679355666502130243146445040756974342613479110721004753470685114656410828800000000000 : Int) = (21445687641872282793187164301861972327552418743754264605666267145095787415515477432707349169938347894304942496532608964790301511471347872166687 : Int) * 1 * 16421619995261569717997619073185152339916184056000085486749401847344857279379358711333004260486292890081513948685226958221442009506941370229312821657600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G038082F01LogY) * q11EdgeS005G038082F01LogP6) / ((1 : Rat) - (q11EdgeS005G038082F01LogY ^ 2)))) = N3.frac (21445687641872282793187164301861972327552418743754264605666267145095787415515477432707349169938347894304942496532608964790301511471347872166687) (8210809997630784858998809536592576169958092028000042743374700923672428639689679355666502130243146445040756974342613479110721004753470685114656410828800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G038082F01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G038082F01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G038082F01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G038082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((505340307505 : Int) * 1099511627776 - (1010680615009 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G038082F01LogUp - q11EdgeS005G038082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1010680615009 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1010680615009 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1010680615009 : Int) = (1 : Int) * 1099511627776 * (1010680615009 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082F01LogUp - q11EdgeS005G038082F01LogDown) / q11EdgeS005G038082F01LogDown) = N3.frac (1) (1010680615009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8210809997630784858998809536592576169958092028000042743374700923672428639689679355666502130243146445040756974342613479110721004753470685114656410828800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (18063781994787726689797380980503667573907802461600094035424342032079343007317294582466304686534922179089665343553749654043586210457635507252244103823360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3423452051786337263446790464908766395536249092656792803757728079568066886079721851033683709501858611372408119758722733517355456657306616 : Int) * 8210809997630784858998809536592576169958092028000042743374700923672428639689679355666502130243146445040756974342613479110721004753470685114656410828800000000000 - (21445687641872282793187164301861972327552418743754264605666267145095787415515477432707349169938347894304942496532608964790301511471347872166687 : Int) * 40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875) * (18063781994787726689797380980503667573907802461600094035424342032079343007317294582466304686534922179089665343553749654043586210457635507252244103823360000000000 : Int) = (-1521731404661703658149006696227528214541560825017141175433438063078764214162751657320411516934231849075273034102710765159544910040186044384744551443134049700369 : Int) * 40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875 * 8210809997630784858998809536592576169958092028000042743374700923672428639689679355666502130243146445040756974342613479110721004753470685114656410828800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082F01LogY) * q11EdgeS005G038082F01LogP6) / ((1 : Rat) - (q11EdgeS005G038082F01LogY ^ 2))))) = N3.frac (-1521731404661703658149006696227528214541560825017141175433438063078764214162751657320411516934231849075273034102710765159544910040186044384744551443134049700369) (18063781994787726689797380980503667573907802461600094035424342032079343007317294582466304686534922179089665343553749654043586210457635507252244103823360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G038082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18063781994787726689797380980503667573907802461600094035424342032079343007317294582466304686534922179089665343553749654043586210457635507252244103823360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (882020605214244467275262743188655643257216917070317091573454200785124170279164774534487533522212997025862565603210432326346982932501733752550981632000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1521731404661703658149006696227528214541560825017141175433438063078764214162751657320411516934231849075273034102710765159544910040186044384744551443134049700369 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 18063781994787726689797380980503667573907802461600094035424342032079343007317294582466304686534922179089665343553749654043586210457635507252244103823360000000000) * (882020605214244467275262743188655643257216917070317091573454200785124170279164774534487533522212997025862565603210432326346982932501733752550981632000000000000000000000 : Int) = (537066804456782900088253408415373418658907764424469553620456232196996156526282065814049942950813780837821174759359401081539473888154448376661777005479429912471493550419 : Int) * 18063781994787726689797380980503667573907802461600094035424342032079343007317294582466304686534922179089665343553749654043586210457635507252244103823360000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082F01LogY) * q11EdgeS005G038082F01LogP6) / ((1 : Rat) - (q11EdgeS005G038082F01LogY ^ 2))))) + ((q11EdgeS005G038082F01LogK : Rat) * L2.lo)) = N3.frac (537066804456782900088253408415373418658907764424469553620456232196996156526282065814049942950813780837821174759359401081539473888154448376661777005479429912471493550419) (882020605214244467275262743188655643257216917070317091573454200785124170279164774534487533522212997025862565603210432326346982932501733752550981632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8210809997630784858998809536592576169958092028000042743374700923672428639689679355666502130243146445040756974342613479110721004753470685114656410828800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (90318909973938633448986904902518337869539012308000470177121710160396715036586472912331523432674610895448326717768748270217931052288177536261220519116800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3423452051786337263446790464908766395536249092656792803757728079568066886079721851033683709501858611372408119758722733517355456657306616 : Int) * 8210809997630784858998809536592576169958092028000042743374700923672428639689679355666502130243146445040756974342613479110721004753470685114656410828800000000000 + (21445687641872282793187164301861972327552418743754264605666267145095787415515477432707349169938347894304942496532608964790301511471347872166687 : Int) * 40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875) * (90318909973938633448986904902518337869539012308000470177121710160396715036586472912331523432674610895448326717768748270217931052288177536261220519116800000000000 : Int) = (-7608657023308517818939905359947419622590189484122314671013977952799999746155881094494734443330655725814683431869900151088989626483532996537089504846017060834731 : Int) * 40638243610951112767014561966202583275213994924794572310115868829649542350123043206448384834655811262317606958117479321500752911279296875 * 8210809997630784858998809536592576169958092028000042743374700923672428639689679355666502130243146445040756974342613479110721004753470685114656410828800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F01LogY) * q11EdgeS005G038082F01LogP6) / ((1 : Rat) - (q11EdgeS005G038082F01LogY ^ 2))))) = N3.frac (-7608657023308517818939905359947419622590189484122314671013977952799999746155881094494734443330655725814683431869900151088989626483532996537089504846017060834731) (90318909973938633448986904902518337869539012308000470177121710160396715036586472912331523432674610895448326717768748270217931052288177536261220519116800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (90318909973938633448986904902518337869539012308000470177121710160396715036586472912331523432674610895448326717768748270217931052288177536261220519116800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1010680615009 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (90318909973938633448986904902518337869539012308000470177121710160396715036586472912331523432674610895448326717768748270217931052288177536261220519116800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-7608657023308517818939905359947419622590189484122314671013977952799999746155881094494734443330655725814683431869900151088989626483532996537089504846017060834731 : Int) * 1010680615009 + (1 : Int) * 90318909973938633448986904902518337869539012308000470177121710160396715036586472912331523432674610895448326717768748270217931052288177536261220519116800000000000) * (90318909973938633448986904902518337869539012308000470177121710160396715036586472912331523432674610895448326717768748270217931052288177536261220519116800000000000 : Int) = (-7608657023219153376174636379831382189655479441253701205104984586993789274939768157772739971831038041756126464554442820375340159392690370799708963610817060834731 : Int) * 90318909973938633448986904902518337869539012308000470177121710160396715036586472912331523432674610895448326717768748270217931052288177536261220519116800000000000 * 1010680615009 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F01LogY) * q11EdgeS005G038082F01LogP6) / ((1 : Rat) - (q11EdgeS005G038082F01LogY ^ 2))))) + ((q11EdgeS005G038082F01LogUp - q11EdgeS005G038082F01LogDown) / q11EdgeS005G038082F01LogDown)) = N3.frac (-7608657023219153376174636379831382189655479441253701205104984586993789274939768157772739971831038041756126464554442820375340159392690370799708963610817060834731) (90318909973938633448986904902518337869539012308000470177121710160396715036586472912331523432674610895448326717768748270217931052288177536261220519116800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G038082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (90318909973938633448986904902518337869539012308000470177121710160396715036586472912331523432674610895448326717768748270217931052288177536261220519116800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (882020605214244467275262743188655643257216917070317091573454200785124170279164774534487533522212997025862565603210432326346982932501733752550981632000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7608657023219153376174636379831382189655479441253701205104984586993789274939768157772739971831038041756126464554442820375340159392690370799708963610817060834731 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 90318909973938633448986904902518337869539012308000470177121710160396715036586472912331523432674610895448326717768748270217931052288177536261220519116800000000000) * (882020605214244467275262743188655643257216917070317091573454200785124170279164774534487533522212997025862565603210432326346982932501733752550981632000000000000000000000 : Int) = (537066804457655604332986963213031597530990885408205129889320926930473034124437454866683871933984754241459555905763557490893309020244376105121071191584326057035704688301 : Int) * 90318909973938633448986904902518337869539012308000470177121710160396715036586472912331523432674610895448326717768748270217931052288177536261220519116800000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F01LogY) * q11EdgeS005G038082F01LogP6) / ((1 : Rat) - (q11EdgeS005G038082F01LogY ^ 2))))) + ((q11EdgeS005G038082F01LogUp - q11EdgeS005G038082F01LogDown) / q11EdgeS005G038082F01LogDown)) + ((q11EdgeS005G038082F01LogK : Rat) * L2.hi)) = N3.frac (537066804457655604332986963213031597530990885408205129889320926930473034124437454866683871933984754241459555905763557490893309020244376105121071191584326057035704688301) (882020605214244467275262743188655643257216917070317091573454200785124170279164774534487533522212997025862565603210432326346982932501733752550981632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (882020605214244467275262743188655643257216917070317091573454200785124170279164774534487533522212997025862565603210432326346982932501733752550981632000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (669498187345 : Int) * 882020605214244467275262743188655643257216917070317091573454200785124170279164774534487533522212997025862565603210432326346982932501733752550981632000000000000000000000 ≤ (537066804456782900088253408415373418658907764424469553620456232196996156526282065814049942950813780837821174759359401081539473888154448376661777005479429912471493550419 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (537066804456782900088253408415373418658907764424469553620456232196996156526282065814049942950813780837821174759359401081539473888154448376661777005479429912471493550419 : Int) * 1099511627776 < ((669498187345 : Int)+1) * 882020605214244467275262743188655643257216917070317091573454200785124170279164774534487533522212997025862565603210432326346982932501733752550981632000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082F01LogY) * q11EdgeS005G038082F01LogP6) / ((1 : Rat) - (q11EdgeS005G038082F01LogY ^ 2))))) + ((q11EdgeS005G038082F01LogK : Rat) * L2.lo))) = N3.frac (669498187345) 1099511627776 := root129_rdn_cert (669498187345 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (882020605214244467275262743188655643257216917070317091573454200785124170279164774534487533522212997025862565603210432326346982932501733752550981632000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((669498187348 : Int)-1) * 882020605214244467275262743188655643257216917070317091573454200785124170279164774534487533522212997025862565603210432326346982932501733752550981632000000000000000000000 < (537066804457655604332986963213031597530990885408205129889320926930473034124437454866683871933984754241459555905763557490893309020244376105121071191584326057035704688301 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (537066804457655604332986963213031597530990885408205129889320926930473034124437454866683871933984754241459555905763557490893309020244376105121071191584326057035704688301 : Int) * 1099511627776 ≤ (669498187348 : Int) * 882020605214244467275262743188655643257216917070317091573454200785124170279164774534487533522212997025862565603210432326346982932501733752550981632000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F01LogY) * q11EdgeS005G038082F01LogP6) / ((1 : Rat) - (q11EdgeS005G038082F01LogY ^ 2))))) + ((q11EdgeS005G038082F01LogUp - q11EdgeS005G038082F01LogDown) / q11EdgeS005G038082F01LogDown)) + ((q11EdgeS005G038082F01LogK : Rat) * L2.hi))) = N3.frac (669498187348) 1099511627776 := root129_rup_cert (669498187348 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G038082F01LogPositive.lo = N3.frac (669498187345) (1099511627776) := by simp only [q11EdgeS005G038082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G038082F01LogPositive.hi = N3.frac (167374546837) (274877906944) := by simp only [q11EdgeS005G038082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (669498187345 : Int) * 1099511627776 = (669498187345 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082F01LogY) * q11EdgeS005G038082F01LogP6) / ((1 : Rat) - (q11EdgeS005G038082F01LogY ^ 2))))) + ((q11EdgeS005G038082F01LogK : Rat) * L2.lo))) = q11EdgeS005G038082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (669498187348 : Int) * 274877906944 = (167374546837 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G038082F01LogY * q11EdgeS005G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F01LogY) * q11EdgeS005G038082F01LogP6) / ((1 : Rat) - (q11EdgeS005G038082F01LogY ^ 2))))) + ((q11EdgeS005G038082F01LogUp - q11EdgeS005G038082F01LogDown) / q11EdgeS005G038082F01LogDown)) + ((q11EdgeS005G038082F01LogK : Rat) * L2.hi))) = q11EdgeS005G038082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G038082F01LogValue : QI := ⟨((669498187345 : Rat) / 1099511627776), ((167374546837 : Rat) / 274877906944)⟩
theorem q11EdgeS005G038082F01LogValue_exact : logI q11EdgeS005G038082F01LogArgument = q11EdgeS005G038082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082F01LogArgument q11EdgeS005G038082F01LogK q11EdgeS005G038082F01LogPositive q11EdgeS005G038082F01LogValue q11EdgeS005G038082F01LogK_exact q11EdgeS005G038082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F01LogArgument = N3.frac (1565063360150707676376535348213583789202570179321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 851310165217739393686262233285359973758025000000 < (1565063360150707676376535348213583789202570179321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082F01LogPositive.lo = N3.frac (669498187345) (1099511627776) := by simp only [q11EdgeS005G038082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082F01LogPositive.hi = N3.frac (167374546837) (274877906944) := by simp only [q11EdgeS005G038082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082F01LogValue.lo = N3.frac (669498187345) (1099511627776) := by simp only [q11EdgeS005G038082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082F01LogValue.hi = N3.frac (167374546837) (274877906944) := by simp only [q11EdgeS005G038082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (669498187345 : Int) * 1099511627776 = (669498187345 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082F01LogPositive.lo = q11EdgeS005G038082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (167374546837 : Int) * 274877906944 = (167374546837 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082F01LogPositive.hi = q11EdgeS005G038082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082F01AtanMagnitude : Rat := ((1248608574196265884279861 : Rat) / 77717363531425000000000)
def q11EdgeS005G038082F01AtanReduced : Rat := ((77717363531425000000000 : Rat) / 1248608574196265884279861)
def q11EdgeS005G038082F01AtanRatio : Rat := ((77717363531425000000000 : Rat) / 1248608574196265884279861)
def q11EdgeS005G038082F01AtanDown : Rat := ((68437096019 : Rat) / 1099511627776)
def q11EdgeS005G038082F01AtanUp : Rat := ((17109274005 : Rat) / 274877906944)
def q11EdgeS005G038082F01AtanIndex : Nat := 0
theorem q11EdgeS005G038082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082F01AtanArgument = q11EdgeS005G038082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082F01AtanArgument = N3.frac (1248608574196265884279861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 77717363531425000000000 ≤ (1248608574196265884279861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G038082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G038082F01AtanMagnitude = N3.frac (1248608574196265884279861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1248608574196265884279861 : Int) * 77717363531425000000000 = (1248608574196265884279861 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G038082F01AtanArgument = q11EdgeS005G038082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G038082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082F01AtanMagnitude = q11EdgeS005G038082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G038082F01AtanMagnitude = N3.frac (1248608574196265884279861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77717363531425000000000 < (1248608574196265884279861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1248608574196265884279861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1248608574196265884279861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77717363531425000000000 * (1248608574196265884279861 : Int) = (77717363531425000000000 : Int) * 1 * (1248608574196265884279861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082F01AtanMagnitude) = N3.frac (77717363531425000000000) (1248608574196265884279861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082F01AtanReduced = N3.frac (77717363531425000000000) (1248608574196265884279861) := by simp only [q11EdgeS005G038082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1248608574196265884279861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1248608574196265884279861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77717363531425000000000 : Int) * 1248608574196265884279861 = (77717363531425000000000 : Int) * 1248608574196265884279861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082F01AtanMagnitude) = q11EdgeS005G038082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082F01AtanIndex_exact : atIdx q11EdgeS005G038082F01AtanReduced = q11EdgeS005G038082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G038082F01AtanReduced = N3.frac (77717363531425000000000) (1248608574196265884279861) := by simp only [q11EdgeS005G038082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1248608574196265884279861 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (77717363531425000000000 : Int) * 8 < (1 : Int) * 1248608574196265884279861 := by decide +kernel
  have hBridge13 : q11EdgeS005G038082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G038082F01AtanIndex]
theorem q11EdgeS005G038082F01AtanRatio_exact : (q11EdgeS005G038082F01AtanReduced - (q11EdgeS005G038082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082F01AtanReduced * ((q11EdgeS005G038082F01AtanIndex : Rat) / 4)) = q11EdgeS005G038082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G038082F01AtanReduced = N3.frac (77717363531425000000000) (1248608574196265884279861) := by simp only [q11EdgeS005G038082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G038082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G038082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1248608574196265884279861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1248608574196265884279861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77717363531425000000000 : Int) * 1 - (0 : Int) * 1248608574196265884279861) * (1248608574196265884279861 : Int) = (77717363531425000000000 : Int) * 1248608574196265884279861 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082F01AtanReduced - ((q11EdgeS005G038082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (77717363531425000000000) (1248608574196265884279861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1248608574196265884279861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77717363531425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1248608574196265884279861 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082F01AtanReduced * ((q11EdgeS005G038082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082F01AtanReduced * ((q11EdgeS005G038082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1248608574196265884279861 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1248608574196265884279861 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (77717363531425000000000 : Int) * 1 * (1248608574196265884279861 : Int) = (77717363531425000000000 : Int) * 1248608574196265884279861 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082F01AtanReduced - ((q11EdgeS005G038082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082F01AtanReduced * ((q11EdgeS005G038082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (77717363531425000000000) (1248608574196265884279861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082F01AtanRatio = N3.frac (77717363531425000000000) (1248608574196265884279861) := by simp only [q11EdgeS005G038082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1248608574196265884279861 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1248608574196265884279861 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (77717363531425000000000 : Int) * 1248608574196265884279861 = (77717363531425000000000 : Int) * 1248608574196265884279861 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082F01AtanReduced - ((q11EdgeS005G038082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082F01AtanReduced * ((q11EdgeS005G038082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082F01AtanDown_exact : rdn q11EdgeS005G038082F01AtanRatio = q11EdgeS005G038082F01AtanDown := by
  have hBridge1 : q11EdgeS005G038082F01AtanRatio = N3.frac (77717363531425000000000) (1248608574196265884279861) := by simp only [q11EdgeS005G038082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1248608574196265884279861 : Nat) := by decide +kernel
  have hInt3 : (68437096019 : Int) * 1248608574196265884279861 ≤ (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 < ((68437096019 : Int)+1) * 1248608574196265884279861 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082F01AtanRatio) = N3.frac (68437096019) 1099511627776 := root129_rdn_cert (68437096019 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68437096019 : Int) * 1099511627776 = (68437096019 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082F01AtanRatio) = q11EdgeS005G038082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082F01AtanUp_exact : rup q11EdgeS005G038082F01AtanRatio = q11EdgeS005G038082F01AtanUp := by
  have hBridge1 : q11EdgeS005G038082F01AtanRatio = N3.frac (77717363531425000000000) (1248608574196265884279861) := by simp only [q11EdgeS005G038082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1248608574196265884279861 : Nat) := by decide +kernel
  have hInt3 : ((68437096020 : Int)-1) * 1248608574196265884279861 < (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 ≤ (68437096020 : Int) * 1248608574196265884279861 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082F01AtanRatio) = N3.frac (68437096020) 1099511627776 := root129_rup_cert (68437096020 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082F01AtanUp = N3.frac (17109274005) (274877906944) := by simp only [q11EdgeS005G038082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68437096020 : Int) * 274877906944 = (17109274005 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082F01AtanRatio) = q11EdgeS005G038082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082F01AtanH0 : Rat := ((8935967778153371070276961241288302342072008554969289089455294836430223745000443146245898004093257274877042675235502573522413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G038082F01AtanH1 : Rat := ((2461346087375934943040654887648119932687524355184588255456196449785562610986013908503682301628842907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G038082F01AtanH2 : Rat := ((1221046848335907566639271228893078778640591256122297420784229743538638756893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G038082F01AtanH3 : Rat := ((144254057107818152179384467519554782160549641622575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G038082F01AtanH4 : Rat := ((13256031290757296490932687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G038082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082F01AtanP1 : Rat := ((4683636111513825648361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G038082F01AtanP2 : Rat := ((21936447225076349044107151925055602021986321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G038082F01AtanP3 : Rat := ((102742336381684842333182302854868683237268572973559934964898069881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G038082F01AtanP4 : Rat := ((481207716858559854178477300074614813721905431834307816531236792822484817323882311115041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G038082F01AtanP5 : Rat := ((2253801839817871279596376548829230649686014302604206356255854305708028482248605067493065176283896058684097801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G038082F01AtanP6 : Rat := ((10555987685167280779888999085243588333805882413383271790765175563137957309108470411542556579712290747298719255175780968079159354161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G038082F01AtanH6_exact : hsum (-q11EdgeS005G038082F01AtanDown ^ 2) 6 0 = q11EdgeS005G038082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge8 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (-4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082F01AtanH5_exact : hsum (-q11EdgeS005G038082F01AtanDown ^ 2) 5 1 = q11EdgeS005G038082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge8 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (-4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4683636111513825648361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH6)) = q11EdgeS005G038082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F01AtanDown ^ 2) 5 0 q11EdgeS005G038082F01AtanH6 q11EdgeS005G038082F01AtanH5 q11EdgeS005G038082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_70feeadb6b1de3cd : q11EdgeS005G038082F01AtanH4 = N3.frac (13256031290757296490932687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanH4_exact : hsum (-q11EdgeS005G038082F01AtanDown ^ 2) 4 2 = q11EdgeS005G038082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge8 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (-4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F01AtanH4 = N3.frac (13256031290757296490932687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70feeadb6b1de3cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4683636111513825648361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4683636111513825648361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH5) = N3.frac (-4683636111513825648361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4683636111513825648361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13256031290757296490932687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH5)) = N3.frac (13256031290757296490932687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13256031290757296490932687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13256031290757296490932687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH5)) = q11EdgeS005G038082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F01AtanDown ^ 2) 4 1 q11EdgeS005G038082F01AtanH5 q11EdgeS005G038082F01AtanH4 q11EdgeS005G038082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_17483ffb096895c9 : q11EdgeS005G038082F01AtanH3 = N3.frac (144254057107818152179384467519554782160549641622575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanH3_exact : hsum (-q11EdgeS005G038082F01AtanDown ^ 2) 3 3 = q11EdgeS005G038082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge8 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (-4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F01AtanH3 = N3.frac (144254057107818152179384467519554782160549641622575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17483ffb096895c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F01AtanH4 = N3.frac (13256031290757296490932687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_70feeadb6b1de3cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4683636111513825648361 : Int) * (13256031290757296490932687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-62086426848748103254332988479605255055382876007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH4) = N3.frac (-62086426848748103254332988479605255055382876007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-62086426848748103254332988479605255055382876007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144254057107818152179384467519554782160549641622575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH4)) = N3.frac (144254057107818152179384467519554782160549641622575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144254057107818152179384467519554782160549641622575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144254057107818152179384467519554782160549641622575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH4)) = q11EdgeS005G038082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F01AtanDown ^ 2) 3 2 q11EdgeS005G038082F01AtanH4 q11EdgeS005G038082F01AtanH3 q11EdgeS005G038082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_400d6d3b913aac15 : q11EdgeS005G038082F01AtanH2 = N3.frac (1221046848335907566639271228893078778640591256122297420784229743538638756893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanH2_exact : hsum (-q11EdgeS005G038082F01AtanDown ^ 2) 2 4 = q11EdgeS005G038082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge8 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (-4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F01AtanH2 = N3.frac (1221046848335907566639271228893078778640591256122297420784229743538638756893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_400d6d3b913aac15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F01AtanH3 = N3.frac (144254057107818152179384467519554782160549641622575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17483ffb096895c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4683636111513825648361 : Int) * (144254057107818152179384467519554782160549641622575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-675633511102554752390787824352750565571016882501303438808670791429349575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH3) = N3.frac (-675633511102554752390787824352750565571016882501303438808670791429349575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-675633511102554752390787824352750565571016882501303438808670791429349575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221046848335907566639271228893078778640591256122297420784229743538638756893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH3)) = N3.frac (1221046848335907566639271228893078778640591256122297420784229743538638756893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221046848335907566639271228893078778640591256122297420784229743538638756893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221046848335907566639271228893078778640591256122297420784229743538638756893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH3)) = q11EdgeS005G038082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F01AtanDown ^ 2) 2 3 q11EdgeS005G038082F01AtanH3 q11EdgeS005G038082F01AtanH2 q11EdgeS005G038082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1e10521c9286146a : q11EdgeS005G038082F01AtanH1 = N3.frac (2461346087375934943040654887648119932687524355184588255456196449785562610986013908503682301628842907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanH1_exact : hsum (-q11EdgeS005G038082F01AtanDown ^ 2) 1 5 = q11EdgeS005G038082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge8 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (-4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F01AtanH1 = N3.frac (2461346087375934943040654887648119932687524355184588255456196449785562610986013908503682301628842907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e10521c9286146a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F01AtanH2 = N3.frac (1221046848335907566639271228893078778640591256122297420784229743538638756893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_400d6d3b913aac15
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4683636111513825648361 : Int) * (1221046848335907566639271228893078778640591256122297420784229743538638756893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5718939112716202125595182977712759678599368137345693832636607249101172290625926772838908782902373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH2) = N3.frac (-5718939112716202125595182977712759678599368137345693832636607249101172290625926772838908782902373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5718939112716202125595182977712759678599368137345693832636607249101172290625926772838908782902373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461346087375934943040654887648119932687524355184588255456196449785562610986013908503682301628842907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH2)) = N3.frac (2461346087375934943040654887648119932687524355184588255456196449785562610986013908503682301628842907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461346087375934943040654887648119932687524355184588255456196449785562610986013908503682301628842907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461346087375934943040654887648119932687524355184588255456196449785562610986013908503682301628842907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH2)) = q11EdgeS005G038082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F01AtanDown ^ 2) 1 4 q11EdgeS005G038082F01AtanH2 q11EdgeS005G038082F01AtanH1 q11EdgeS005G038082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e0f90e2b38896921 : q11EdgeS005G038082F01AtanH0 = N3.frac (8935967778153371070276961241288302342072008554969289089455294836430223745000443146245898004093257274877042675235502573522413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanH0_exact : hsum (-q11EdgeS005G038082F01AtanDown ^ 2) 0 6 = q11EdgeS005G038082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge8 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (-4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F01AtanH0 = N3.frac (8935967778153371070276961241288302342072008554969289089455294836430223745000443146245898004093257274877042675235502573522413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e0f90e2b38896921
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F01AtanH1 = N3.frac (2461346087375934943040654887648119932687524355184588255456196449785562610986013908503682301628842907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1e10521c9286146a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4683636111513825648361 : Int) * (2461346087375934943040654887648119932687524355184588255456196449785562610986013908503682301628842907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11528049417767192880798689702133802480422017183970382502939833983120265287911593145823145022420311048361815650067491025427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH1) = N3.frac (-11528049417767192880798689702133802480422017183970382502939833983120265287911593145823145022420311048361815650067491025427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11528049417767192880798689702133802480422017183970382502939833983120265287911593145823145022420311048361815650067491025427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935967778153371070276961241288302342072008554969289089455294836430223745000443146245898004093257274877042675235502573522413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH1)) = N3.frac (8935967778153371070276961241288302342072008554969289089455294836430223745000443146245898004093257274877042675235502573522413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935967778153371070276961241288302342072008554969289089455294836430223745000443146245898004093257274877042675235502573522413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935967778153371070276961241288302342072008554969289089455294836430223745000443146245898004093257274877042675235502573522413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082F01AtanDown ^ 2)) * q11EdgeS005G038082F01AtanH1)) = q11EdgeS005G038082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F01AtanDown ^ 2) 0 5 q11EdgeS005G038082F01AtanH1 q11EdgeS005G038082F01AtanH0 q11EdgeS005G038082F01AtanH1_exact hBridge33
theorem q11EdgeS005G038082F01AtanP0_exact : (q11EdgeS005G038082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G038082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_11bc802cf9e9d43d : q11EdgeS005G038082F01AtanP1 = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanP1_exact : (q11EdgeS005G038082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G038082F01AtanP1 = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11bc802cf9e9d43d
  have hBridge2 : q11EdgeS005G038082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge10 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4683636111513825648361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F01AtanP0 * (q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4683636111513825648361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4683636111513825648361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F01AtanP0 * (q11EdgeS005G038082F01AtanDown ^ 2)) = q11EdgeS005G038082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F01AtanDown ^ 2) 0 q11EdgeS005G038082F01AtanP0 q11EdgeS005G038082F01AtanP1 q11EdgeS005G038082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_893733d1d170056b : q11EdgeS005G038082F01AtanP2 = N3.frac (21936447225076349044107151925055602021986321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanP2_exact : (q11EdgeS005G038082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G038082F01AtanP2 = N3.frac (21936447225076349044107151925055602021986321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_893733d1d170056b
  have hBridge2 : q11EdgeS005G038082F01AtanP1 = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11bc802cf9e9d43d
  have hBridge3 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge10 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4683636111513825648361 : Int) * (4683636111513825648361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21936447225076349044107151925055602021986321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F01AtanP1 * (q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (21936447225076349044107151925055602021986321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21936447225076349044107151925055602021986321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21936447225076349044107151925055602021986321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F01AtanP1 * (q11EdgeS005G038082F01AtanDown ^ 2)) = q11EdgeS005G038082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F01AtanDown ^ 2) 1 q11EdgeS005G038082F01AtanP1 q11EdgeS005G038082F01AtanP2 q11EdgeS005G038082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2d25b2f4aafbee2f : q11EdgeS005G038082F01AtanP3 = N3.frac (102742336381684842333182302854868683237268572973559934964898069881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanP3_exact : (q11EdgeS005G038082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G038082F01AtanP3 = N3.frac (102742336381684842333182302854868683237268572973559934964898069881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2d25b2f4aafbee2f
  have hBridge2 : q11EdgeS005G038082F01AtanP2 = N3.frac (21936447225076349044107151925055602021986321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_893733d1d170056b
  have hBridge3 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge10 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21936447225076349044107151925055602021986321 : Int) * (4683636111513825648361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (102742336381684842333182302854868683237268572973559934964898069881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F01AtanP2 * (q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (102742336381684842333182302854868683237268572973559934964898069881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102742336381684842333182302854868683237268572973559934964898069881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (102742336381684842333182302854868683237268572973559934964898069881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F01AtanP2 * (q11EdgeS005G038082F01AtanDown ^ 2)) = q11EdgeS005G038082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F01AtanDown ^ 2) 2 q11EdgeS005G038082F01AtanP2 q11EdgeS005G038082F01AtanP3 q11EdgeS005G038082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c4868793a5c55595 : q11EdgeS005G038082F01AtanP4 = N3.frac (481207716858559854178477300074614813721905431834307816531236792822484817323882311115041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanP4_exact : (q11EdgeS005G038082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G038082F01AtanP4 = N3.frac (481207716858559854178477300074614813721905431834307816531236792822484817323882311115041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4868793a5c55595
  have hBridge2 : q11EdgeS005G038082F01AtanP3 = N3.frac (102742336381684842333182302854868683237268572973559934964898069881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2d25b2f4aafbee2f
  have hBridge3 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge10 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102742336381684842333182302854868683237268572973559934964898069881 : Int) * (4683636111513825648361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (481207716858559854178477300074614813721905431834307816531236792822484817323882311115041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F01AtanP3 * (q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (481207716858559854178477300074614813721905431834307816531236792822484817323882311115041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (481207716858559854178477300074614813721905431834307816531236792822484817323882311115041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (481207716858559854178477300074614813721905431834307816531236792822484817323882311115041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F01AtanP3 * (q11EdgeS005G038082F01AtanDown ^ 2)) = q11EdgeS005G038082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F01AtanDown ^ 2) 3 q11EdgeS005G038082F01AtanP3 q11EdgeS005G038082F01AtanP4 q11EdgeS005G038082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a3dd310100c37498 : q11EdgeS005G038082F01AtanP5 = N3.frac (2253801839817871279596376548829230649686014302604206356255854305708028482248605067493065176283896058684097801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanP5_exact : (q11EdgeS005G038082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G038082F01AtanP5 = N3.frac (2253801839817871279596376548829230649686014302604206356255854305708028482248605067493065176283896058684097801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3dd310100c37498
  have hBridge2 : q11EdgeS005G038082F01AtanP4 = N3.frac (481207716858559854178477300074614813721905431834307816531236792822484817323882311115041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c4868793a5c55595
  have hBridge3 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge10 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (481207716858559854178477300074614813721905431834307816531236792822484817323882311115041 : Int) * (4683636111513825648361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2253801839817871279596376548829230649686014302604206356255854305708028482248605067493065176283896058684097801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F01AtanP4 * (q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (2253801839817871279596376548829230649686014302604206356255854305708028482248605067493065176283896058684097801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2253801839817871279596376548829230649686014302604206356255854305708028482248605067493065176283896058684097801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2253801839817871279596376548829230649686014302604206356255854305708028482248605067493065176283896058684097801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F01AtanP4 * (q11EdgeS005G038082F01AtanDown ^ 2)) = q11EdgeS005G038082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F01AtanDown ^ 2) 4 q11EdgeS005G038082F01AtanP4 q11EdgeS005G038082F01AtanP5 q11EdgeS005G038082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f6f5ffded4dca3a5 : q11EdgeS005G038082F01AtanP6 = N3.frac (10555987685167280779888999085243588333805882413383271790765175563137957309108470411542556579712290747298719255175780968079159354161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanP6_exact : (q11EdgeS005G038082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G038082F01AtanP6 = N3.frac (10555987685167280779888999085243588333805882413383271790765175563137957309108470411542556579712290747298719255175780968079159354161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f6f5ffded4dca3a5
  have hBridge2 : q11EdgeS005G038082F01AtanP5 = N3.frac (2253801839817871279596376548829230649686014302604206356255854305708028482248605067493065176283896058684097801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3dd310100c37498
  have hBridge3 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68437096019 : Int) * (68437096019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4683636111513825648361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F01AtanDown ^ 2) = (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanDown) := pow_two q11EdgeS005G038082F01AtanDown
  have hBridge10 : (q11EdgeS005G038082F01AtanDown ^ 2) = N3.frac (4683636111513825648361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2253801839817871279596376548829230649686014302604206356255854305708028482248605067493065176283896058684097801 : Int) * (4683636111513825648361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10555987685167280779888999085243588333805882413383271790765175563137957309108470411542556579712290747298719255175780968079159354161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F01AtanP5 * (q11EdgeS005G038082F01AtanDown ^ 2)) = N3.frac (10555987685167280779888999085243588333805882413383271790765175563137957309108470411542556579712290747298719255175780968079159354161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10555987685167280779888999085243588333805882413383271790765175563137957309108470411542556579712290747298719255175780968079159354161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10555987685167280779888999085243588333805882413383271790765175563137957309108470411542556579712290747298719255175780968079159354161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F01AtanP5 * (q11EdgeS005G038082F01AtanDown ^ 2)) = q11EdgeS005G038082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F01AtanDown ^ 2) 5 q11EdgeS005G038082F01AtanP5 q11EdgeS005G038082F01AtanP6 q11EdgeS005G038082F01AtanP5_exact hBridge19
def q11EdgeS005G038082F01AtanSeries : QI := ⟨((9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501 : Rat) / (45045 * 2 ^ 520)), ((9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G038082F01AtanShifted : QI := ⟨((9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501 : Rat) / (45045 * 2 ^ 520)), ((9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G038082F01AtanPositive : QI := ⟨((4448956112640617301206501270414764791685672909567404434792852594096778832578339489682830307716965532160483596251398110208657644765352444746643014311893025355657528532610843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4448956112643299494401855072100574278643091541525527473545431120405742312630269221673942116140292213648974526015402788510770344647197089367755146295986545214745157712773905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G038082F01AtanValue : QI := ⟨((829379952623 : Rat) / 549755813888), ((51836247039 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_76510dd11012e048 : q11EdgeS005G038082F01AtanSeries.lo = N3.frac (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3028370c72c30bb3 : q11EdgeS005G038082F01AtanSeries.hi = N3.frac (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanSeries_exact : atser q11EdgeS005G038082F01AtanRatio = q11EdgeS005G038082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082F01AtanRatio q11EdgeS005G038082F01AtanDown q11EdgeS005G038082F01AtanUp q11EdgeS005G038082F01AtanH0 q11EdgeS005G038082F01AtanP6 q11EdgeS005G038082F01AtanSeries
    q11EdgeS005G038082F01AtanDown_exact q11EdgeS005G038082F01AtanUp_exact q11EdgeS005G038082F01AtanH0_exact q11EdgeS005G038082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F01AtanDown = N3.frac (68437096019) (1099511627776) := by simp only [q11EdgeS005G038082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082F01AtanUp = N3.frac (17109274005) (274877906944) := by simp only [q11EdgeS005G038082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082F01AtanH0 = N3.frac (8935967778153371070276961241288302342072008554969289089455294836430223745000443146245898004093257274877042675235502573522413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e0f90e2b38896921
  have hBridge7 : q11EdgeS005G038082F01AtanP6 = N3.frac (10555987685167280779888999085243588333805882413383271790765175563137957309108470411542556579712290747298719255175780968079159354161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f6f5ffded4dca3a5
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (68437096019 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (68437096019 : Int) * (8935967778153371070276961241288302342072008554969289089455294836430223745000443146245898004093257274877042675235502573522413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (611551684856172346445081193393588974645884632888622677011221093128730121630249098797180981091010703151230445983852723061874985529573847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanH0) = N3.frac (611551684856172346445081193393588974645884632888622677011221093128730121630249098797180981091010703151230445983852723061874985529573847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (68437096019 : Int) * (10555987685167280779888999085243588333805882413383271790765175563137957309108470411542556579712290747298719255175780968079159354161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (722421142785174736810396634558618620804781398431734422192970397495864781306979252840958390550510269267327714542189084835746202713518384185059 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanP6) = N3.frac (722421142785174736810396634558618620804781398431734422192970397495864781306979252840958390550510269267327714542189084835746202713518384185059) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (722421142785174736810396634558618620804781398431734422192970397495864781306979252840958390550510269267327714542189084835746202713518384185059 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (722421142785174736810396634558618620804781398431734422192970397495864781306979252840958390550510269267327714542189084835746202713518384185059 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanP6) / (13 : Rat)) = N3.frac (722421142785174736810396634558618620804781398431734422192970397495864781306979252840958390550510269267327714542189084835746202713518384185059) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((611551684856172346445081193393588974645884632888622677011221093128730121630249098797180981091010703151230445983852723061874985529573847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (722421142785174736810396634558618620804781398431734422192970397495864781306979252840958390550510269267327714542189084835746202713518384185059 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanH0) - ((q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanP6) / (13 : Rat))) = N3.frac (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((611551684856172346445081193393588974645884632888622677011221093128730121630249098797180981091010703151230445983852723061874985529573847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (722421142785174736810396634558618620804781398431734422192970397495864781306979252840958390550510269267327714542189084835746202713518384185059 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9611168084068924763488957842941676166186528405644858989433538698859013267934206894198905922564009113776879027989052418622971411097004707538721638495482547957371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanH0) + ((q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanP6) / (13 : Rat))) = N3.frac (9611168084068924763488957842941676166186528405644858989433538698859013267934206894198905922564009113776879027989052418622971411097004707538721638495482547957371) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((17109274005 : Int) * 1099511627776 - (68437096019 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082F01AtanUp - q11EdgeS005G038082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9611168084068924763488957842941676166186528405644858989433538698859013267934206894198905922564009113776879027989052418622971411097004707538721638495482547957371 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanH0) + ((q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G038082F01AtanUp - q11EdgeS005G038082F01AtanDown)) = N3.frac (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G038082F01AtanSeries.lo = N3.frac (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76510dd11012e048
  have hBridge52 : q11EdgeS005G038082F01AtanSeries.hi = N3.frac (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3028370c72c30bb3
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanH0) - ((q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanP6) / (13 : Rat))) = q11EdgeS005G038082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanH0) + ((q11EdgeS005G038082F01AtanDown * q11EdgeS005G038082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G038082F01AtanUp - q11EdgeS005G038082F01AtanDown)) = q11EdgeS005G038082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dd2eb5376a0ddb2c : q11EdgeS005G038082F01AtanShifted.lo = N3.frac (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35e21830d7ce080c : q11EdgeS005G038082F01AtanShifted.hi = N3.frac (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanShifted_exact : atanS q11EdgeS005G038082F01AtanReduced = q11EdgeS005G038082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082F01AtanReduced q11EdgeS005G038082F01AtanRatio q11EdgeS005G038082F01AtanIndex q11EdgeS005G038082F01AtanSeries q11EdgeS005G038082F01AtanShifted
    q11EdgeS005G038082F01AtanIndex_exact q11EdgeS005G038082F01AtanRatio_exact q11EdgeS005G038082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F01AtanSeries.lo = N3.frac (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76510dd11012e048
  have hBridge5 : q11EdgeS005G038082F01AtanSeries.hi = N3.frac (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3028370c72c30bb3
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G038082F01AtanSeries.lo) = N3.frac (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G038082F01AtanSeries.hi) = N3.frac (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G038082F01AtanShifted.lo = N3.frac (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd2eb5376a0ddb2c
  have hBridge17 : q11EdgeS005G038082F01AtanShifted.hi = N3.frac (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35e21830d7ce080c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G038082F01AtanSeries.lo) = q11EdgeS005G038082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G038082F01AtanSeries.hi) = q11EdgeS005G038082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G038082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_66d679fe1f446f8b : q11EdgeS005G038082F01AtanPositive.lo = N3.frac (4448956112640617301206501270414764791685672909567404434792852594096778832578339489682830307716965532160483596251398110208657644765352444746643014311893025355657528532610843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e73c1b2d73371db2 : q11EdgeS005G038082F01AtanPositive.hi = N3.frac (4448956112643299494401855072100574278643091541525527473545431120405742312630269221673942116140292213648974526015402788510770344647197089367755146295986545214745157712773905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F01AtanPositive_exact : atanP q11EdgeS005G038082F01AtanMagnitude = q11EdgeS005G038082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082F01AtanMagnitude q11EdgeS005G038082F01AtanReduced q11EdgeS005G038082F01AtanShifted q11EdgeS005G038082F01AtanPositive
    q11EdgeS005G038082F01AtanReduced_exact q11EdgeS005G038082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F01AtanMagnitude = N3.frac (1248608574196265884279861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77717363531425000000000 < (1248608574196265884279861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082F01AtanShifted.lo = N3.frac (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd2eb5376a0ddb2c
  have hBridge24 : q11EdgeS005G038082F01AtanShifted.hi = N3.frac (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35e21830d7ce080c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9611168084209543926937941713004260213402561581887304592769882324349463993180531764174042264922328302189374023829946822735335172425330161603195179307104388935291 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4448956112640617301206501270414764791685672909567404434792852594096778832578339489682830307716965532160483596251398110208657644765352444746643014311893025355657528532610843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082F01AtanShifted.hi) = N3.frac (4448956112640617301206501270414764791685672909567404434792852594096778832578339489682830307716965532160483596251398110208657644765352444746643014311893025355657528532610843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9611168084068919757110438341680750070137850914417816812298447566939467470649352247855971465197786925935232512952886396041909633726646795817536833813080145498501 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4448956112643299494401855072100574278643091541525527473545431120405742312630269221673942116140292213648974526015402788510770344647197089367755146295986545214745157712773905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082F01AtanShifted.lo) = N3.frac (4448956112643299494401855072100574278643091541525527473545431120405742312630269221673942116140292213648974526015402788510770344647197089367755146295986545214745157712773905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082F01AtanPositive.lo = N3.frac (4448956112640617301206501270414764791685672909567404434792852594096778832578339489682830307716965532160483596251398110208657644765352444746643014311893025355657528532610843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66d679fe1f446f8b
  have hBridge46 : q11EdgeS005G038082F01AtanPositive.hi = N3.frac (4448956112643299494401855072100574278643091541525527473545431120405742312630269221673942116140292213648974526015402788510770344647197089367755146295986545214745157712773905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e73c1b2d73371db2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4448956112640617301206501270414764791685672909567404434792852594096778832578339489682830307716965532160483596251398110208657644765352444746643014311893025355657528532610843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4448956112640617301206501270414764791685672909567404434792852594096778832578339489682830307716965532160483596251398110208657644765352444746643014311893025355657528532610843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082F01AtanShifted.hi) = q11EdgeS005G038082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4448956112643299494401855072100574278643091541525527473545431120405742312630269221673942116140292213648974526015402788510770344647197089367755146295986545214745157712773905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4448956112643299494401855072100574278643091541525527473545431120405742312630269221673942116140292213648974526015402788510770344647197089367755146295986545214745157712773905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082F01AtanShifted.lo) = q11EdgeS005G038082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082F01AtanValue_exact : atanI q11EdgeS005G038082F01AtanArgument = q11EdgeS005G038082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082F01AtanArgument q11EdgeS005G038082F01AtanMagnitude q11EdgeS005G038082F01AtanPositive q11EdgeS005G038082F01AtanValue
    q11EdgeS005G038082F01AtanMagnitude_exact q11EdgeS005G038082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F01AtanArgument = N3.frac (1248608574196265884279861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 77717363531425000000000 ≤ (1248608574196265884279861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G038082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082F01AtanPositive.lo = N3.frac (4448956112640617301206501270414764791685672909567404434792852594096778832578339489682830307716965532160483596251398110208657644765352444746643014311893025355657528532610843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66d679fe1f446f8b
  have hBridge10 : q11EdgeS005G038082F01AtanPositive.hi = N3.frac (4448956112643299494401855072100574278643091541525527473545431120405742312630269221673942116140292213648974526015402788510770344647197089367755146295986545214745157712773905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e73c1b2d73371db2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1658759905246 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4448956112640617301206501270414764791685672909567404434792852594096778832578339489682830307716965532160483596251398110208657644765352444746643014311893025355657528532610843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86518037240842684323359241919697311495722248046741772417142154441592625516940860796112030545142377698416655343406725991584205590251807948781536639764281280112748749737951232 rfl
  have hInt13 : (4448956112640617301206501270414764791685672909567404434792852594096778832578339489682830307716965532160483596251398110208657644765352444746643014311893025355657528532610843057 : Int) * 1099511627776 < ((1658759905246 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2862479561412791526371523355952286764736250571233455296428355039076214311664030445698225995631264677478817158387112141980619620831936342652962133865504557119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS005G038082F01AtanPositive.lo) = N3.frac (1658759905246) 1099511627776 := root129_rdn_cert (1658759905246 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1658759905248 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4448956112643299494401855072100574278643091541525527473545431120405742312630269221673942116140292213648974526015402788510770344647197089367755146295986545214745157712773905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86623044820377725422758568822514858610666033301688682803322012158750319854735597848761656791684117153654214048050404908548456075306670599456426213316748985878453218101428223 rfl
  have hInt17 : (4448956112643299494401855072100574278643091541525527473545431120405742312630269221673942116140292213648974526015402788510770344647197089367755146295986545214745157712773905999 : Int) * 1099511627776 ≤ (1658759905248 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2862374553833256485272124029049469217621306785978508386042175181359056617326235708645576369384722938023579599682468463063655370346881480002287244291952089414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS005G038082F01AtanPositive.hi) = N3.frac (1658759905248) 1099511627776 := root129_rup_cert (1658759905248 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G038082F01AtanValue.lo = N3.frac (829379952623) (549755813888) := by simp only [q11EdgeS005G038082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G038082F01AtanValue.hi = N3.frac (51836247039) (34359738368) := by simp only [q11EdgeS005G038082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1658759905246 : Int) * 549755813888 = (829379952623 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G038082F01AtanPositive.lo) = q11EdgeS005G038082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1658759905248 : Int) * 34359738368 = (51836247039 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G038082F01AtanPositive.hi) = q11EdgeS005G038082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G038082F01 : EV := ⟨⟨((-223801399005 : Rat) / 274877906944), ((-895205596017 : Rat) / 1099511627776)⟩, ⟨((669498187345 : Rat) / 2199023255552), ((167374546837 : Rat) / 549755813888)⟩, ⟨((829379952623 : Rat) / 549755813888), ((51836247039 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS005G038082F01AtU_exact : edge q11EdgeS005G038082F01U q11EdgeS005G038082Y = q11EdgeS005G038082F01 := by
  refine q11Edge082_exact q11EdgeS005G038082F01U q11EdgeS005G038082Y q11EdgeS005G038082F01LogArgument q11EdgeS005G038082F01AtanArgument q11EdgeS005G038082F01LogValue q11EdgeS005G038082F01AtanValue q11EdgeS005G038082F01
    q11EdgeS005G038082F01LogArgument_exact q11EdgeS005G038082F01AtanArgument_exact q11EdgeS005G038082F01LogValue_exact q11EdgeS005G038082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F01U = N3.frac (1248608574196265884279861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 922664708991158604445000 ≤ (1248608574196265884279861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G038082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082F01LogValue.lo = N3.frac (669498187345) (1099511627776) := by simp only [q11EdgeS005G038082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082F01LogValue.hi = N3.frac (167374546837) (274877906944) := by simp only [q11EdgeS005G038082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (669498187345 : Int) * (2199023255552 : Int) = (669498187345 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.lo) = N3.frac (669498187345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (167374546837 : Int) * (549755813888 : Int) = (167374546837 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.hi) = N3.frac (167374546837) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082F01AtanValue.lo = N3.frac (829379952623) (549755813888) := by simp only [q11EdgeS005G038082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082F01AtanValue.hi = N3.frac (51836247039) (34359738368) := by simp only [q11EdgeS005G038082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((669498187345 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1529525068207 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.lo) - (1 : Rat)) = N3.frac (-1529525068207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1248608574196265884279861 : Int) * (-1529525068207 : Int) * (2028961152148676279931020918128640000 : Int) = (-1909778114611388596857861565101479227 : Int) * 922664708991158604445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.lo) - (1 : Rat))) = N3.frac (-1909778114611388596857861565101479227) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (829379952623 : Int) * (1585125900116153343696110092288 : Int) = (201428822761492920223993046875 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082F01AtanValue.lo) = N3.frac (201428822761492920223993046875) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1909778114611388596857861565101479227 : Int) * 1585125900116153343696110092288 + (201428822761492920223993046875 : Int) * 2028961152148676279931020918128640000) * (2028961152148676279931020918128640000 : Int) = (-1651949221476677658971150465101479227 : Int) * 2028961152148676279931020918128640000 * 1585125900116153343696110092288 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F01AtanValue.lo)) = N3.frac (-1651949221476677658971150465101479227) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((167374546837 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-382381267051 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.hi) - (1 : Rat)) = N3.frac (-382381267051) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1248608574196265884279861 : Int) * (-382381267051 : Int) * (507240288037169069982755229532160000 : Int) = (-477444528651910692783818191862159911 : Int) * 922664708991158604445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.hi) - (1 : Rat))) = N3.frac (-477444528651910692783818191862159911) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (99070368757259583981006880768 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (51836247039 : Int) * (99070368757259583981006880768 : Int) = (12589301422608486686564296875 : Int) * 184532941798231720889 * 34359738368 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082F01AtanValue.hi) = N3.frac (12589301422608486686564296875) (99070368757259583981006880768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (99070368757259583981006880768 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-477444528651910692783818191862159911 : Int) * 99070368757259583981006880768 + (12589301422608486686564296875 : Int) * 507240288037169069982755229532160000) * (507240288037169069982755229532160000 : Int) = (-412987305368155240948608991862159911 : Int) * 507240288037169069982755229532160000 * 99070368757259583981006880768 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F01AtanValue.hi)) = N3.frac (-412987305368155240948608991862159911) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2028961152148676279931020918128640000 : Nat) := by decide +kernel
  have hInt79 : (-895205596020 : Int) * 2028961152148676279931020918128640000 ≤ (-1651949221476677658971150465101479227 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1651949221476677658971150465101479227 : Int) * 1099511627776 < ((-895205596020 : Int)+1) * 2028961152148676279931020918128640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F01AtanValue.lo))) = N3.frac (-895205596020) 1099511627776 := root129_rdn_cert (-895205596020 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (507240288037169069982755229532160000 : Nat) := by decide +kernel
  have hInt83 : ((-895205596017 : Int)-1) * 507240288037169069982755229532160000 < (-412987305368155240948608991862159911 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-412987305368155240948608991862159911 : Int) * 1099511627776 ≤ (-895205596017 : Int) * 507240288037169069982755229532160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F01AtanValue.hi))) = N3.frac (-895205596017) 1099511627776 := root129_rup_cert (-895205596017 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082F01.g.lo = N3.frac (-223801399005) (274877906944) := by simp only [q11EdgeS005G038082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-895205596020 : Int) * 274877906944 = (-223801399005 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F01AtanValue.lo))) = q11EdgeS005G038082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082F01.g.hi = N3.frac (-895205596017) (1099511627776) := by simp only [q11EdgeS005G038082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-895205596017 : Int) * 1099511627776 = (-895205596017 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F01AtanValue.hi))) = q11EdgeS005G038082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082F01.l.lo = N3.frac (669498187345) (2199023255552) := by simp only [q11EdgeS005G038082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (669498187345 : Int) * 2199023255552 = (669498187345 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.lo) = q11EdgeS005G038082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082F01.l.hi = N3.frac (167374546837) (549755813888) := by simp only [q11EdgeS005G038082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (167374546837 : Int) * 549755813888 = (167374546837 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F01LogValue.hi) = q11EdgeS005G038082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082F01.a.lo = N3.frac (829379952623) (549755813888) := by simp only [q11EdgeS005G038082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (829379952623 : Int) * 549755813888 = (829379952623 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082F01AtanValue.lo = q11EdgeS005G038082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082F01.a.hi = N3.frac (51836247039) (34359738368) := by simp only [q11EdgeS005G038082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (51836247039 : Int) * 34359738368 = (51836247039 : Int) * 34359738368 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082F01AtanValue.hi = q11EdgeS005G038082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082F01_exact : edge (q11EdgeS005G038082X + frequencyEdge 1) q11EdgeS005G038082Y = q11EdgeS005G038082F01 := by
  rw [q11EdgeS005G038082F01U_exact]
  exact q11EdgeS005G038082F01AtU_exact

end Li2Lean.P0.Q11Data
end
