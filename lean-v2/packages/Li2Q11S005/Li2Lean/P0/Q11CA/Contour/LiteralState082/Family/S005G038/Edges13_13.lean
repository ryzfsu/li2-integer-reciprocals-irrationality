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

def q11EdgeS005G038082F04U : Rat := ((4016602701169741697614861 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082F04LogArgument : Rat := ((16139137247638340991800126675213296908496288049321 : Rat) / 851310165217739393686262233285359973758025000000)
def q11EdgeS005G038082F04AtanArgument : Rat := ((4016602701169741697614861 : Rat) / 77717363531425000000000)
theorem q11EdgeS005G038082F04U_exact : q11EdgeS005G038082X + frequencyEdge 4 = q11EdgeS005G038082F04U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 2 + (9 : Int) * 922664708991158604445000) * (922664708991158604445000 : Int) = (4016602701169741697614861 : Int) * 922664708991158604445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X + frequencyEdge 4) = N3.frac (4016602701169741697614861) (922664708991158604445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082F04U = N3.frac (4016602701169741697614861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4016602701169741697614861 : Int) * 922664708991158604445000 = (4016602701169741697614861 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X + frequencyEdge 4) = q11EdgeS005G038082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082F04LogArgument_exact : q11EdgeS005G038082F04U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082F04LogArgument := by
  have hBridge1 : q11EdgeS005G038082F04U = N3.frac (4016602701169741697614861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4016602701169741697614861 : Int) * (4016602701169741697614861 : Int) * (851310165217739393686262233285359973758025000000 : Int) = (16133097259044065323253164144588296908496288049321 : Int) * 922664708991158604445000 * 922664708991158604445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F04U * q11EdgeS005G038082F04U) = N3.frac (16133097259044065323253164144588296908496288049321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04U ^ 2) = (q11EdgeS005G038082F04U * q11EdgeS005G038082F04U) := pow_two q11EdgeS005G038082F04U
  have hBridge8 : (q11EdgeS005G038082F04U ^ 2) = N3.frac (16133097259044065323253164144588296908496288049321) (851310165217739393686262233285359973758025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16133097259044065323253164144588296908496288049321 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 851310165217739393686262233285359973758025000000) * (851310165217739393686262233285359973758025000000 : Int) = (16139137247638340991800126675213296908496288049321 : Int) * 851310165217739393686262233285359973758025000000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082F04U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (16139137247638340991800126675213296908496288049321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082F04LogArgument = N3.frac (16139137247638340991800126675213296908496288049321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16139137247638340991800126675213296908496288049321 : Int) * 851310165217739393686262233285359973758025000000 = (16139137247638340991800126675213296908496288049321 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082F04U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082F04AtanArgument_exact : q11EdgeS005G038082F04U / q11EdgeS005G038082Y = q11EdgeS005G038082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G038082F04U = N3.frac (4016602701169741697614861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4016602701169741697614861 : Int) * 184532941798231720889 * (77717363531425000000000 : Int) = (4016602701169741697614861 : Int) * 922664708991158604445000 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F04U / q11EdgeS005G038082Y) = N3.frac (4016602701169741697614861) (77717363531425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082F04AtanArgument = N3.frac (4016602701169741697614861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4016602701169741697614861 : Int) * 77717363531425000000000 = (4016602701169741697614861 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082F04U / q11EdgeS005G038082Y) = q11EdgeS005G038082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082F04LogK : Int := 4
def q11EdgeS005G038082F04LogDown : Rat := ((325695942543 : Rat) / 274877906944)
def q11EdgeS005G038082F04LogUp : Rat := ((1302783770173 : Rat) / 1099511627776)
def q11EdgeS005G038082F04LogY : Rat := ((50818035599 : Rat) / 600573849487)
theorem q11EdgeS005G038082F04LogK_exact : logRed q11EdgeS005G038082F04LogArgument = q11EdgeS005G038082F04LogK := by
  have hBridge1 : q11EdgeS005G038082F04LogArgument = N3.frac (16139137247638340991800126675213296908496288049321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (851310165217739393686262233285359973758025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-186030590487971631736530728150607501554516594919 : Int) * 16139137247638340991800126675213296908496288049321 + (3526767745545081736793796333034251062958576998626 : Int) * 851310165217739393686262233285359973758025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082F04LogArgument.num = (16139137247638340991800126675213296908496288049321 : Int) ∧ q11EdgeS005G038082F04LogArgument.den = (851310165217739393686262233285359973758025000000 : Nat) := N3.canonical hInt2 (-186030590487971631736530728150607501554516594919) (3526767745545081736793796333034251062958576998626) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 163 ≤ 16139137247638340991800126675213296908496288049321 := by decide +kernel
  have hInt6 : (16139137247638340991800126675213296908496288049321 : Nat) < 2 ^ (163 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 16139137247638340991800126675213296908496288049321 = 163 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 159 ≤ 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hInt9 : (851310165217739393686262233285359973758025000000 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 851310165217739393686262233285359973758025000000 = 159 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (13620962643483830298980195732565759580128400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16139137247638340991800126675213296908496288049321 : Int) * 1 * (13620962643483830298980195732565759580128400000000 : Int) = (16139137247638340991800126675213296908496288049321 : Int) * 851310165217739393686262233285359973758025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082F04LogArgument / pow2z (4 : Int)) = N3.frac (16139137247638340991800126675213296908496288049321) (13620962643483830298980195732565759580128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13620962643483830298980195732565759580128400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (16139137247638340991800126675213296908496288049321 : Int) * 3 ≤ (4 : Int) * 13620962643483830298980195732565759580128400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G038082F04LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (13620962643483830298980195732565759580128400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 13620962643483830298980195732565759580128400000000 ≤ (16139137247638340991800126675213296908496288049321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G038082F04LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (163 : Int) - 159 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082F04LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16139137247638340991800126675213296908496288049321 : Int) - (Nat.log2 851310165217739393686262233285359973758025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G038082F04LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G038082F04LogDown_exact : rdn (q11EdgeS005G038082F04LogArgument / pow2z q11EdgeS005G038082F04LogK) = q11EdgeS005G038082F04LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G038082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G038082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F04LogArgument = N3.frac (16139137247638340991800126675213296908496288049321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13620962643483830298980195732565759580128400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16139137247638340991800126675213296908496288049321 : Int) * 1 * (13620962643483830298980195732565759580128400000000 : Int) = (16139137247638340991800126675213296908496288049321 : Int) * 851310165217739393686262233285359973758025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F04LogArgument / pow2z q11EdgeS005G038082F04LogK) = N3.frac (16139137247638340991800126675213296908496288049321) (13620962643483830298980195732565759580128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13620962643483830298980195732565759580128400000000 : Nat) := by decide +kernel
  have hInt17 : (1302783770172 : Int) * 13620962643483830298980195732565759580128400000000 ≤ (16139137247638340991800126675213296908496288049321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (16139137247638340991800126675213296908496288049321 : Int) * 1099511627776 < ((1302783770172 : Int)+1) * 13620962643483830298980195732565759580128400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G038082F04LogArgument / pow2z q11EdgeS005G038082F04LogK)) = N3.frac (1302783770172) 1099511627776 := root129_rdn_cert (1302783770172 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082F04LogDown = N3.frac (325695942543) (274877906944) := by simp only [q11EdgeS005G038082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1302783770172 : Int) * 274877906944 = (325695942543 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G038082F04LogArgument / pow2z q11EdgeS005G038082F04LogK)) = q11EdgeS005G038082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082F04LogUp_exact : rup (q11EdgeS005G038082F04LogArgument / pow2z q11EdgeS005G038082F04LogK) = q11EdgeS005G038082F04LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082F04LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G038082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G038082F04LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F04LogArgument = N3.frac (16139137247638340991800126675213296908496288049321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (13620962643483830298980195732565759580128400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16139137247638340991800126675213296908496288049321 : Int) * 1 * (13620962643483830298980195732565759580128400000000 : Int) = (16139137247638340991800126675213296908496288049321 : Int) * 851310165217739393686262233285359973758025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F04LogArgument / pow2z q11EdgeS005G038082F04LogK) = N3.frac (16139137247638340991800126675213296908496288049321) (13620962643483830298980195732565759580128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13620962643483830298980195732565759580128400000000 : Nat) := by decide +kernel
  have hInt17 : ((1302783770173 : Int)-1) * 13620962643483830298980195732565759580128400000000 < (16139137247638340991800126675213296908496288049321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (16139137247638340991800126675213296908496288049321 : Int) * 1099511627776 ≤ (1302783770173 : Int) * 13620962643483830298980195732565759580128400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G038082F04LogArgument / pow2z q11EdgeS005G038082F04LogK)) = N3.frac (1302783770173) 1099511627776 := root129_rup_cert (1302783770173 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082F04LogUp = N3.frac (1302783770173) (1099511627776) := by simp only [q11EdgeS005G038082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1302783770173 : Int) * 1099511627776 = (1302783770173 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G038082F04LogArgument / pow2z q11EdgeS005G038082F04LogK)) = q11EdgeS005G038082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082F04LogY_exact : logCoordinate q11EdgeS005G038082F04LogDown = q11EdgeS005G038082F04LogY := by
  have hBridge1 : q11EdgeS005G038082F04LogDown = N3.frac (325695942543) (274877906944) := by simp only [q11EdgeS005G038082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((325695942543 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (50818035599 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082F04LogDown - (1 : Rat)) = N3.frac (50818035599) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((325695942543 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (600573849487 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082F04LogDown + (1 : Rat)) = N3.frac (600573849487) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50818035599 : Int) * 274877906944 * (600573849487 : Int) = (50818035599 : Int) * 274877906944 * (600573849487 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082F04LogDown - (1 : Rat)) / (q11EdgeS005G038082F04LogDown + (1 : Rat))) = N3.frac (50818035599) (600573849487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082F04LogDown = ((q11EdgeS005G038082F04LogDown - (1 : Rat)) / (q11EdgeS005G038082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082F04LogDown = N3.frac (50818035599) (600573849487) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50818035599 : Int) * 600573849487 = (50818035599 : Int) * 600573849487 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082F04LogDown = q11EdgeS005G038082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082F04LogH0 : Rat := ((21203479801390659336847370456373712622971724775394738093600974405209260037539963018339167112704731798736782170710956969452 : Rat) / 21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785)
def q11EdgeS005G038082F04LogH1 : Rat := ((19632905290904031816461770105800812021563974307662778519951497071150004573447573809345635715988067 : Rat) / 58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265)
def q11EdgeS005G038082F04LogH2 : Rat := ((32685829748341961575121618993925036651965624242629613043038194598770639712 : Rat) / 162592963529810187439198939827379438401747608077708781923544132387999878185)
def q11EdgeS005G038082F04LogH3 : Rat := ((12951698552392942305700318762713702158985245760815 : Rat) / 90156886769835601223909064581982775931703336934773)
def q11EdgeS005G038082F04LogH4 : Rat := ((3990820690243242113394068 : Rat) / 35708205920075739286153731)
def q11EdgeS005G038082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082F04LogP1 : Rat := ((2582472742141231288801 : Rat) / 360688948687633730163169)
def q11EdgeS005G038082F04LogP2 : Rat := ((6669165463902450471312171001620391468017601 : Rat) / 130096517705390477956578736770537916207364122561)
def q11EdgeS005G038082F04LogP3 : Rat := ((17222938023357758122862796707532986585680966305122212161782186401 : Rat) / 46924376199079419174371988406170112092856452547679302142436979044155809)
def q11EdgeS005G038082F04LogP4 : Rat := ((44477767984909187400500823124285223206072886151914935370030855553166236044456845795201 : Rat) / 16925103919068978111808068172024214982329084353609727171137756009487819537642925077493429198721)
def q11EdgeS005G038082F04LogP5 : Rat := ((114862623452309896302663794122548229365773222827903218616973059961421213940458039754160717574825554930844001 : Rat) / 6104697938997939195851750314561202183251019299488603991933643202008788729267674294392321459884164647884957808256106849)
def q11EdgeS005G038082F04LogP6 : Rat := ((296629594156422440483709524927052482330801311074160926190279991288473018613631468044305270854889552359107911912353860687909332801 : Rat) / 2201897081672731078032296634482843433570440388689920238087367675884378505760081765967871818287430784465310061931390303955917080471757468444481)
theorem q11EdgeS005G038082F04LogH6_exact : hsum (q11EdgeS005G038082F04LogY ^ 2) 6 0 = q11EdgeS005G038082F04LogH6 := by
  have hBridge1 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge8 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082F04LogH5_exact : hsum (q11EdgeS005G038082F04LogY ^ 2) 5 1 = q11EdgeS005G038082F04LogH5 := by
  have hBridge1 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge8 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2582472742141231288801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 360688948687633730163169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH6)) = q11EdgeS005G038082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F04LogY ^ 2) 5 0 q11EdgeS005G038082F04LogH6 q11EdgeS005G038082F04LogH5 q11EdgeS005G038082F04LogH6_exact hBridge32
theorem q11EdgeS005G038082F04LogH4_exact : hsum (q11EdgeS005G038082F04LogY ^ 2) 4 2 = q11EdgeS005G038082F04LogH4 := by
  have hBridge1 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge8 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F04LogH4 = N3.frac (3990820690243242113394068) (35708205920075739286153731) := by simp only [q11EdgeS005G038082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3967578435563971031794859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2582472742141231288801 : Int) * (1 : Int) * (3967578435563971031794859 : Int) = (2582472742141231288801 : Int) * 360688948687633730163169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH5) = N3.frac (2582472742141231288801) (3967578435563971031794859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3967578435563971031794859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35708205920075739286153731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3967578435563971031794859 + (2582472742141231288801 : Int) * 9) * (35708205920075739286153731 : Int) = (3990820690243242113394068 : Int) * 9 * 3967578435563971031794859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH5)) = N3.frac (3990820690243242113394068) (35708205920075739286153731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35708205920075739286153731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35708205920075739286153731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3990820690243242113394068 : Int) * 35708205920075739286153731 = (3990820690243242113394068 : Int) * 35708205920075739286153731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH5)) = q11EdgeS005G038082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F04LogY ^ 2) 4 1 q11EdgeS005G038082F04LogH5 q11EdgeS005G038082F04LogH4 q11EdgeS005G038082F04LogH5_exact hBridge32
theorem q11EdgeS005G038082F04LogH3_exact : hsum (q11EdgeS005G038082F04LogY ^ 2) 3 3 = q11EdgeS005G038082F04LogH3 := by
  have hBridge1 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge8 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F04LogH3 = N3.frac (12951698552392942305700318762713702158985245760815) (90156886769835601223909064581982775931703336934773) := by simp only [q11EdgeS005G038082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F04LogH4 = N3.frac (3990820690243242113394068) (35708205920075739286153731) := by simp only [q11EdgeS005G038082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35708205920075739286153731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12879555252833657317701294940283253704529048133539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2582472742141231288801 : Int) * (3990820690243242113394068 : Int) * (12879555252833657317701294940283253704529048133539 : Int) = (10306185651326426857003403204349779208028232468 : Int) * 360688948687633730163169 * 35708205920075739286153731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH4) = N3.frac (10306185651326426857003403204349779208028232468) (12879555252833657317701294940283253704529048133539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12879555252833657317701294940283253704529048133539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (90156886769835601223909064581982775931703336934773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12879555252833657317701294940283253704529048133539 + (10306185651326426857003403204349779208028232468 : Int) * 7) * (90156886769835601223909064581982775931703336934773 : Int) = (12951698552392942305700318762713702158985245760815 : Int) * 7 * 12879555252833657317701294940283253704529048133539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH4)) = N3.frac (12951698552392942305700318762713702158985245760815) (90156886769835601223909064581982775931703336934773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90156886769835601223909064581982775931703336934773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90156886769835601223909064581982775931703336934773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12951698552392942305700318762713702158985245760815 : Int) * 90156886769835601223909064581982775931703336934773 = (12951698552392942305700318762713702158985245760815 : Int) * 90156886769835601223909064581982775931703336934773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH4)) = q11EdgeS005G038082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F04LogY ^ 2) 3 2 q11EdgeS005G038082F04LogH4 q11EdgeS005G038082F04LogH3 q11EdgeS005G038082F04LogH4_exact hBridge32
theorem q11EdgeS005G038082F04LogH2_exact : hsum (q11EdgeS005G038082F04LogY ^ 2) 2 4 = q11EdgeS005G038082F04LogH2 := by
  have hBridge1 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge8 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F04LogH2 = N3.frac (32685829748341961575121618993925036651965624242629613043038194598770639712) (162592963529810187439198939827379438401747608077708781923544132387999878185) := by simp only [q11EdgeS005G038082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F04LogH3 = N3.frac (12951698552392942305700318762713702158985245760815) (90156886769835601223909064581982775931703336934773) := by simp only [q11EdgeS005G038082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (90156886769835601223909064581982775931703336934773 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32518592705962037487839787965475887680349521615541756384708826477599975637 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2582472742141231288801 : Int) * (12951698552392942305700318762713702158985245760815 : Int) * (32518592705962037487839787965475887680349521615541756384708826477599975637 : Int) = (33447408475984817456366205689829794323220525417571331665873624234132815 : Int) * 360688948687633730163169 * 90156886769835601223909064581982775931703336934773 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH3) = N3.frac (33447408475984817456366205689829794323220525417571331665873624234132815) (32518592705962037487839787965475887680349521615541756384708826477599975637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32518592705962037487839787965475887680349521615541756384708826477599975637 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (162592963529810187439198939827379438401747608077708781923544132387999878185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 32518592705962037487839787965475887680349521615541756384708826477599975637 + (33447408475984817456366205689829794323220525417571331665873624234132815 : Int) * 5) * (162592963529810187439198939827379438401747608077708781923544132387999878185 : Int) = (32685829748341961575121618993925036651965624242629613043038194598770639712 : Int) * 5 * 32518592705962037487839787965475887680349521615541756384708826477599975637 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH3)) = N3.frac (32685829748341961575121618993925036651965624242629613043038194598770639712) (162592963529810187439198939827379438401747608077708781923544132387999878185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162592963529810187439198939827379438401747608077708781923544132387999878185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (162592963529810187439198939827379438401747608077708781923544132387999878185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (32685829748341961575121618993925036651965624242629613043038194598770639712 : Int) * 162592963529810187439198939827379438401747608077708781923544132387999878185 = (32685829748341961575121618993925036651965624242629613043038194598770639712 : Int) * 162592963529810187439198939827379438401747608077708781923544132387999878185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH3)) = q11EdgeS005G038082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F04LogY ^ 2) 2 3 q11EdgeS005G038082F04LogH3 q11EdgeS005G038082F04LogH2 q11EdgeS005G038082F04LogH3_exact hBridge32
theorem q11EdgeS005G038082F04LogH1_exact : hsum (q11EdgeS005G038082F04LogY ^ 2) 1 5 = q11EdgeS005G038082F04LogH1 := by
  have hBridge1 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge8 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F04LogH1 = N3.frac (19632905290904031816461770105800812021563974307662778519951497071150004573447573809345635715988067) (58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265) := by simp only [q11EdgeS005G038082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F04LogH2 = N3.frac (32685829748341961575121618993925036651965624242629613043038194598770639712) (162592963529810187439198939827379438401747608077708781923544132387999878185) := by simp only [q11EdgeS005G038082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (162592963529810187439198939827379438401747608077708781923544132387999878185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2582472742141231288801 : Int) * (32685829748341961575121618993925036651965624242629613043038194598770639712 : Int) * (58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 : Int) = (84410264379362097323451367112843716973881879243543637287388880191573007469995344840724991465312 : Int) * 360688948687633730163169 * 162592963529810187439198939827379438401747608077708781923544132387999878185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH2) = N3.frac (84410264379362097323451367112843716973881879243543637287388880191573007469995344840724991465312) (58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 + (84410264379362097323451367112843716973881879243543637287388880191573007469995344840724991465312 : Int) * 3) * (58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 : Int) = (19632905290904031816461770105800812021563974307662778519951497071150004573447573809345635715988067 : Int) * 3 * 58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH2)) = N3.frac (19632905290904031816461770105800812021563974307662778519951497071150004573447573809345635715988067) (58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19632905290904031816461770105800812021563974307662778519951497071150004573447573809345635715988067 : Int) * 58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 = (19632905290904031816461770105800812021563974307662778519951497071150004573447573809345635715988067 : Int) * 58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH2)) = q11EdgeS005G038082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F04LogY ^ 2) 1 4 q11EdgeS005G038082F04LogH2 q11EdgeS005G038082F04LogH1 q11EdgeS005G038082F04LogH2_exact hBridge32
theorem q11EdgeS005G038082F04LogH0_exact : hsum (q11EdgeS005G038082F04LogY ^ 2) 0 6 = q11EdgeS005G038082F04LogH0 := by
  have hBridge1 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge8 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F04LogH0 = N3.frac (21203479801390659336847370456373712622971724775394738093600974405209260037539963018339167112704731798736782170710956969452) (21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785) := by simp only [q11EdgeS005G038082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F04LogH1 = N3.frac (19632905290904031816461770105800812021563974307662778519951497071150004573447573809345635715988067) (58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265) := by simp only [q11EdgeS005G038082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2582472742141231288801 : Int) * (19632905290904031816461770105800812021563974307662778519951497071150004573447573809345635715988067 : Int) * (21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 : Int) = (50701442762800023221055616419147058006942902666725261550900710248807090627471588269773254206101293815403365103546737667 : Int) * 360688948687633730163169 * 58645485079574009157414956216063904913770277285257704647992324572875294697932735393514732173568265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH1) = N3.frac (50701442762800023221055616419147058006942902666725261550900710248807090627471588269773254206101293815403365103546737667) (21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 + (50701442762800023221055616419147058006942902666725261550900710248807090627471588269773254206101293815403365103546737667 : Int) * 1) * (21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 : Int) = (21203479801390659336847370456373712622971724775394738093600974405209260037539963018339167112704731798736782170710956969452 : Int) * 1 * 21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH1)) = N3.frac (21203479801390659336847370456373712622971724775394738093600974405209260037539963018339167112704731798736782170710956969452) (21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21203479801390659336847370456373712622971724775394738093600974405209260037539963018339167112704731798736782170710956969452 : Int) * 21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 = (21203479801390659336847370456373712622971724775394738093600974405209260037539963018339167112704731798736782170710956969452 : Int) * 21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082F04LogY ^ 2) * q11EdgeS005G038082F04LogH1)) = q11EdgeS005G038082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F04LogY ^ 2) 0 5 q11EdgeS005G038082F04LogH1 q11EdgeS005G038082F04LogH0 q11EdgeS005G038082F04LogH1_exact hBridge32
theorem q11EdgeS005G038082F04LogP0_exact : (q11EdgeS005G038082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082F04LogP0 := by
  have hBridge1 : q11EdgeS005G038082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082F04LogP1_exact : (q11EdgeS005G038082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082F04LogP1 := by
  have hBridge1 : q11EdgeS005G038082F04LogP1 = N3.frac (2582472742141231288801) (360688948687633730163169) := by simp only [q11EdgeS005G038082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge10 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2582472742141231288801 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 1 * 360688948687633730163169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F04LogP0 * (q11EdgeS005G038082F04LogY ^ 2)) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2582472742141231288801 : Int) * 360688948687633730163169 = (2582472742141231288801 : Int) * 360688948687633730163169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F04LogP0 * (q11EdgeS005G038082F04LogY ^ 2)) = q11EdgeS005G038082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F04LogY ^ 2) 0 q11EdgeS005G038082F04LogP0 q11EdgeS005G038082F04LogP1 q11EdgeS005G038082F04LogP0_exact hBridge19
theorem q11EdgeS005G038082F04LogP2_exact : (q11EdgeS005G038082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082F04LogP2 := by
  have hBridge1 : q11EdgeS005G038082F04LogP2 = N3.frac (6669165463902450471312171001620391468017601) (130096517705390477956578736770537916207364122561) := by simp only [q11EdgeS005G038082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F04LogP1 = N3.frac (2582472742141231288801) (360688948687633730163169) := by simp only [q11EdgeS005G038082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge10 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge9.trans hBridge8
  have hInt11 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (130096517705390477956578736770537916207364122561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2582472742141231288801 : Int) * (2582472742141231288801 : Int) * (130096517705390477956578736770537916207364122561 : Int) = (6669165463902450471312171001620391468017601 : Int) * 360688948687633730163169 * 360688948687633730163169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F04LogP1 * (q11EdgeS005G038082F04LogY ^ 2)) = N3.frac (6669165463902450471312171001620391468017601) (130096517705390477956578736770537916207364122561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130096517705390477956578736770537916207364122561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (130096517705390477956578736770537916207364122561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6669165463902450471312171001620391468017601 : Int) * 130096517705390477956578736770537916207364122561 = (6669165463902450471312171001620391468017601 : Int) * 130096517705390477956578736770537916207364122561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F04LogP1 * (q11EdgeS005G038082F04LogY ^ 2)) = q11EdgeS005G038082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F04LogY ^ 2) 1 q11EdgeS005G038082F04LogP1 q11EdgeS005G038082F04LogP2 q11EdgeS005G038082F04LogP1_exact hBridge19
theorem q11EdgeS005G038082F04LogP3_exact : (q11EdgeS005G038082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082F04LogP3 := by
  have hBridge1 : q11EdgeS005G038082F04LogP3 = N3.frac (17222938023357758122862796707532986585680966305122212161782186401) (46924376199079419174371988406170112092856452547679302142436979044155809) := by simp only [q11EdgeS005G038082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F04LogP2 = N3.frac (6669165463902450471312171001620391468017601) (130096517705390477956578736770537916207364122561) := by simp only [q11EdgeS005G038082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge10 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge9.trans hBridge8
  have hInt11 : (130096517705390477956578736770537916207364122561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (46924376199079419174371988406170112092856452547679302142436979044155809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6669165463902450471312171001620391468017601 : Int) * (2582472742141231288801 : Int) * (46924376199079419174371988406170112092856452547679302142436979044155809 : Int) = (17222938023357758122862796707532986585680966305122212161782186401 : Int) * 130096517705390477956578736770537916207364122561 * 360688948687633730163169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F04LogP2 * (q11EdgeS005G038082F04LogY ^ 2)) = N3.frac (17222938023357758122862796707532986585680966305122212161782186401) (46924376199079419174371988406170112092856452547679302142436979044155809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46924376199079419174371988406170112092856452547679302142436979044155809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (46924376199079419174371988406170112092856452547679302142436979044155809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17222938023357758122862796707532986585680966305122212161782186401 : Int) * 46924376199079419174371988406170112092856452547679302142436979044155809 = (17222938023357758122862796707532986585680966305122212161782186401 : Int) * 46924376199079419174371988406170112092856452547679302142436979044155809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F04LogP2 * (q11EdgeS005G038082F04LogY ^ 2)) = q11EdgeS005G038082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F04LogY ^ 2) 2 q11EdgeS005G038082F04LogP2 q11EdgeS005G038082F04LogP3 q11EdgeS005G038082F04LogP2_exact hBridge19
theorem q11EdgeS005G038082F04LogP4_exact : (q11EdgeS005G038082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082F04LogP4 := by
  have hBridge1 : q11EdgeS005G038082F04LogP4 = N3.frac (44477767984909187400500823124285223206072886151914935370030855553166236044456845795201) (16925103919068978111808068172024214982329084353609727171137756009487819537642925077493429198721) := by simp only [q11EdgeS005G038082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F04LogP3 = N3.frac (17222938023357758122862796707532986585680966305122212161782186401) (46924376199079419174371988406170112092856452547679302142436979044155809) := by simp only [q11EdgeS005G038082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge10 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge9.trans hBridge8
  have hInt11 : (46924376199079419174371988406170112092856452547679302142436979044155809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16925103919068978111808068172024214982329084353609727171137756009487819537642925077493429198721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17222938023357758122862796707532986585680966305122212161782186401 : Int) * (2582472742141231288801 : Int) * (16925103919068978111808068172024214982329084353609727171137756009487819537642925077493429198721 : Int) = (44477767984909187400500823124285223206072886151914935370030855553166236044456845795201 : Int) * 46924376199079419174371988406170112092856452547679302142436979044155809 * 360688948687633730163169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F04LogP3 * (q11EdgeS005G038082F04LogY ^ 2)) = N3.frac (44477767984909187400500823124285223206072886151914935370030855553166236044456845795201) (16925103919068978111808068172024214982329084353609727171137756009487819537642925077493429198721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16925103919068978111808068172024214982329084353609727171137756009487819537642925077493429198721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16925103919068978111808068172024214982329084353609727171137756009487819537642925077493429198721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44477767984909187400500823124285223206072886151914935370030855553166236044456845795201 : Int) * 16925103919068978111808068172024214982329084353609727171137756009487819537642925077493429198721 = (44477767984909187400500823124285223206072886151914935370030855553166236044456845795201 : Int) * 16925103919068978111808068172024214982329084353609727171137756009487819537642925077493429198721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F04LogP3 * (q11EdgeS005G038082F04LogY ^ 2)) = q11EdgeS005G038082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F04LogY ^ 2) 3 q11EdgeS005G038082F04LogP3 q11EdgeS005G038082F04LogP4 q11EdgeS005G038082F04LogP3_exact hBridge19
theorem q11EdgeS005G038082F04LogP5_exact : (q11EdgeS005G038082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082F04LogP5 := by
  have hBridge1 : q11EdgeS005G038082F04LogP5 = N3.frac (114862623452309896302663794122548229365773222827903218616973059961421213940458039754160717574825554930844001) (6104697938997939195851750314561202183251019299488603991933643202008788729267674294392321459884164647884957808256106849) := by simp only [q11EdgeS005G038082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F04LogP4 = N3.frac (44477767984909187400500823124285223206072886151914935370030855553166236044456845795201) (16925103919068978111808068172024214982329084353609727171137756009487819537642925077493429198721) := by simp only [q11EdgeS005G038082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge10 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge9.trans hBridge8
  have hInt11 : (16925103919068978111808068172024214982329084353609727171137756009487819537642925077493429198721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6104697938997939195851750314561202183251019299488603991933643202008788729267674294392321459884164647884957808256106849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44477767984909187400500823124285223206072886151914935370030855553166236044456845795201 : Int) * (2582472742141231288801 : Int) * (6104697938997939195851750314561202183251019299488603991933643202008788729267674294392321459884164647884957808256106849 : Int) = (114862623452309896302663794122548229365773222827903218616973059961421213940458039754160717574825554930844001 : Int) * 16925103919068978111808068172024214982329084353609727171137756009487819537642925077493429198721 * 360688948687633730163169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F04LogP4 * (q11EdgeS005G038082F04LogY ^ 2)) = N3.frac (114862623452309896302663794122548229365773222827903218616973059961421213940458039754160717574825554930844001) (6104697938997939195851750314561202183251019299488603991933643202008788729267674294392321459884164647884957808256106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6104697938997939195851750314561202183251019299488603991933643202008788729267674294392321459884164647884957808256106849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6104697938997939195851750314561202183251019299488603991933643202008788729267674294392321459884164647884957808256106849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (114862623452309896302663794122548229365773222827903218616973059961421213940458039754160717574825554930844001 : Int) * 6104697938997939195851750314561202183251019299488603991933643202008788729267674294392321459884164647884957808256106849 = (114862623452309896302663794122548229365773222827903218616973059961421213940458039754160717574825554930844001 : Int) * 6104697938997939195851750314561202183251019299488603991933643202008788729267674294392321459884164647884957808256106849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F04LogP4 * (q11EdgeS005G038082F04LogY ^ 2)) = q11EdgeS005G038082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F04LogY ^ 2) 4 q11EdgeS005G038082F04LogP4 q11EdgeS005G038082F04LogP5 q11EdgeS005G038082F04LogP4_exact hBridge19
theorem q11EdgeS005G038082F04LogP6_exact : (q11EdgeS005G038082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082F04LogP6 := by
  have hBridge1 : q11EdgeS005G038082F04LogP6 = N3.frac (296629594156422440483709524927052482330801311074160926190279991288473018613631468044305270854889552359107911912353860687909332801) (2201897081672731078032296634482843433570440388689920238087367675884378505760081765967871818287430784465310061931390303955917080471757468444481) := by simp only [q11EdgeS005G038082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F04LogP5 = N3.frac (114862623452309896302663794122548229365773222827903218616973059961421213940458039754160717574825554930844001) (6104697938997939195851750314561202183251019299488603991933643202008788729267674294392321459884164647884957808256106849) := by simp only [q11EdgeS005G038082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge10 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge9.trans hBridge8
  have hInt11 : (6104697938997939195851750314561202183251019299488603991933643202008788729267674294392321459884164647884957808256106849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2201897081672731078032296634482843433570440388689920238087367675884378505760081765967871818287430784465310061931390303955917080471757468444481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (114862623452309896302663794122548229365773222827903218616973059961421213940458039754160717574825554930844001 : Int) * (2582472742141231288801 : Int) * (2201897081672731078032296634482843433570440388689920238087367675884378505760081765967871818287430784465310061931390303955917080471757468444481 : Int) = (296629594156422440483709524927052482330801311074160926190279991288473018613631468044305270854889552359107911912353860687909332801 : Int) * 6104697938997939195851750314561202183251019299488603991933643202008788729267674294392321459884164647884957808256106849 * 360688948687633730163169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F04LogP5 * (q11EdgeS005G038082F04LogY ^ 2)) = N3.frac (296629594156422440483709524927052482330801311074160926190279991288473018613631468044305270854889552359107911912353860687909332801) (2201897081672731078032296634482843433570440388689920238087367675884378505760081765967871818287430784465310061931390303955917080471757468444481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2201897081672731078032296634482843433570440388689920238087367675884378505760081765967871818287430784465310061931390303955917080471757468444481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2201897081672731078032296634482843433570440388689920238087367675884378505760081765967871818287430784465310061931390303955917080471757468444481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (296629594156422440483709524927052482330801311074160926190279991288473018613631468044305270854889552359107911912353860687909332801 : Int) * 2201897081672731078032296634482843433570440388689920238087367675884378505760081765967871818287430784465310061931390303955917080471757468444481 = (296629594156422440483709524927052482330801311074160926190279991288473018613631468044305270854889552359107911912353860687909332801 : Int) * 2201897081672731078032296634482843433570440388689920238087367675884378505760081765967871818287430784465310061931390303955917080471757468444481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F04LogP5 * (q11EdgeS005G038082F04LogY ^ 2)) = q11EdgeS005G038082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F04LogY ^ 2) 5 q11EdgeS005G038082F04LogP5 q11EdgeS005G038082F04LogP6 q11EdgeS005G038082F04LogP5_exact hBridge19
def q11EdgeS005G038082F04LogPositive : QI := ⟨((3235011646275 : Rat) / 1099511627776), ((3235011646277 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082F04LogPositive_exact : logPos q11EdgeS005G038082F04LogArgument q11EdgeS005G038082F04LogK = q11EdgeS005G038082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082F04LogArgument q11EdgeS005G038082F04LogK q11EdgeS005G038082F04LogDown q11EdgeS005G038082F04LogUp q11EdgeS005G038082F04LogY q11EdgeS005G038082F04LogH0 q11EdgeS005G038082F04LogP6 q11EdgeS005G038082F04LogPositive
    q11EdgeS005G038082F04LogDown_exact q11EdgeS005G038082F04LogUp_exact q11EdgeS005G038082F04LogY_exact q11EdgeS005G038082F04LogH0_exact q11EdgeS005G038082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F04LogDown = N3.frac (325695942543) (274877906944) := by simp only [q11EdgeS005G038082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082F04LogUp = N3.frac (1302783770173) (1099511627776) := by simp only [q11EdgeS005G038082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082F04LogY = N3.frac (50818035599) (600573849487) := by simp only [q11EdgeS005G038082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082F04LogH0 = N3.frac (21203479801390659336847370456373712622971724775394738093600974405209260037539963018339167112704731798736782170710956969452) (21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785) := by simp only [q11EdgeS005G038082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082F04LogP6 = N3.frac (296629594156422440483709524927052482330801311074160926190279991288473018613631468044305270854889552359107911912353860687909332801) (2201897081672731078032296634482843433570440388689920238087367675884378505760081765967871818287430784465310061931390303955917080471757468444481) := by simp only [q11EdgeS005G038082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (325695942543 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (600573849487 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 600573849487 ≤ (50818035599 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G038082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50818035599 : Int) * (21203479801390659336847370456373712622971724775394738093600974405209260037539963018339167112704731798736782170710956969452 : Int) * (12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295 : Int) = (1077519191369747975885991404281540204521972774806440079717895711425012027632153917051103284189439105723953099581897906412968891521748 : Int) * 600573849487 * 21152778358627859313626314839954565564964781872728012832050073694960452946912491430069393858498630504921378805607410231785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogH0) = N3.frac (1077519191369747975885991404281540204521972774806440079717895711425012027632153917051103284189439105723953099581897906412968891521748) (12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1077519191369747975885991404281540204521972774806440079717895711425012027632153917051103284189439105723953099581897906412968891521748 : Int) * (12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295 : Int) = (2155038382739495951771982808563080409043945549612880159435791422850024055264307834102206568378878211447906199163795812825937783043496 : Int) * 1 * 12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogH0)) = N3.frac (2155038382739495951771982808563080409043945549612880159435791422850024055264307834102206568378878211447906199163795812825937783043496) (12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2201897081672731078032296634482843433570440388689920238087367675884378505760081765967871818287430784465310061931390303955917080471757468444481 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1322401806514383340650395771082835866356919949009365934183117959332613736332893309047201808273864470053399462907169448928672125370297736807943884109831247 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50818035599 : Int) * (296629594156422440483709524927052482330801311074160926190279991288473018613631468044305270854889552359107911912353860687909332801 : Int) * (1322401806514383340650395771082835866356919949009365934183117959332613736332893309047201808273864470053399462907169448928672125370297736807943884109831247 : Int) = (15074133275557997954983609417318330925227979520362582876192460045075031738258513569742136163527114434998320299444554660323263103165556382799 : Int) * 600573849487 * 2201897081672731078032296634482843433570440388689920238087367675884378505760081765967871818287430784465310061931390303955917080471757468444481 := by decide +kernel
  have hBridge31 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogP6) = N3.frac (15074133275557997954983609417318330925227979520362582876192460045075031738258513569742136163527114434998320299444554660323263103165556382799) (1322401806514383340650395771082835866356919949009365934183117959332613736332893309047201808273864470053399462907169448928672125370297736807943884109831247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (600573849487 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (50818035599 : Int) * (50818035599 : Int) * (360688948687633730163169 : Int) = (2582472742141231288801 : Int) * 600573849487 * 600573849487 := by decide +kernel
  have hBridge36 : (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) = N3.frac (2582472742141231288801) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G038082F04LogY ^ 2) = (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogY) := pow_two q11EdgeS005G038082F04LogY
  have hBridge38 : (q11EdgeS005G038082F04LogY ^ 2) = N3.frac (2582472742141231288801) (360688948687633730163169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 360688948687633730163169 - (2582472742141231288801 : Int) * 1) * (360688948687633730163169 : Int) = (358106475945492498874368 : Int) * 1 * 360688948687633730163169 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G038082F04LogY ^ 2)) = N3.frac (358106475945492498874368) (360688948687633730163169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1322401806514383340650395771082835866356919949009365934183117959332613736332893309047201808273864470053399462907169448928672125370297736807943884109831247 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (360688948687633730163169 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1312933630037373349174622046921635394039760054126035793343194675447431398520587063489144701492296565458329969842934441916954161614787404702018004670480384 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (358106475945492498874368 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (15074133275557997954983609417318330925227979520362582876192460045075031738258513569742136163527114434998320299444554660323263103165556382799 : Int) * 360688948687633730163169 * (1312933630037373349174622046921635394039760054126035793343194675447431398520587063489144701492296565458329969842934441916954161614787404702018004670480384 : Int) = (15074133275557997954983609417318330925227979520362582876192460045075031738258513569742136163527114434998320299444554660323263103165556382799 : Int) * 1322401806514383340650395771082835866356919949009365934183117959332613736332893309047201808273864470053399462907169448928672125370297736807943884109831247 * (358106475945492498874368 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogP6) / ((1 : Rat) - (q11EdgeS005G038082F04LogY ^ 2))) = N3.frac (15074133275557997954983609417318330925227979520362582876192460045075031738258513569742136163527114434998320299444554660323263103165556382799) (1312933630037373349174622046921635394039760054126035793343194675447431398520587063489144701492296565458329969842934441916954161614787404702018004670480384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1312933630037373349174622046921635394039760054126035793343194675447431398520587063489144701492296565458329969842934441916954161614787404702018004670480384 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (656466815018686674587311023460817697019880027063017896671597337723715699260293531744572350746148282729164984921467220958477080807393702351009002335240192 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (15074133275557997954983609417318330925227979520362582876192460045075031738258513569742136163527114434998320299444554660323263103165556382799 : Int) * (656466815018686674587311023460817697019880027063017896671597337723715699260293531744572350746148282729164984921467220958477080807393702351009002335240192 : Int) = (15074133275557997954983609417318330925227979520362582876192460045075031738258513569742136163527114434998320299444554660323263103165556382799 : Int) * 1 * 1312933630037373349174622046921635394039760054126035793343194675447431398520587063489144701492296565458329969842934441916954161614787404702018004670480384 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogP6) / ((1 : Rat) - (q11EdgeS005G038082F04LogY ^ 2)))) = N3.frac (15074133275557997954983609417318330925227979520362582876192460045075031738258513569742136163527114434998320299444554660323263103165556382799) (656466815018686674587311023460817697019880027063017896671597337723715699260293531744572350746148282729164984921467220958477080807393702351009002335240192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G038082F04LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G038082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G038082F04LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G038082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1302783770173 : Int) * 274877906944 - (325695942543 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G038082F04LogUp - q11EdgeS005G038082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1302783770172 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (325695942543 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1302783770172 : Int) = (1 : Int) * 1099511627776 * (325695942543 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G038082F04LogUp - q11EdgeS005G038082F04LogDown) / q11EdgeS005G038082F04LogDown) = N3.frac (1) (1302783770172) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (656466815018686674587311023460817697019880027063017896671597337723715699260293531744572350746148282729164984921467220958477080807393702351009002335240192 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2155038382739495951771982808563080409043945549612880159435791422850024055264307834102206568378878211447906199163795812825937783043496 : Int) * 656466815018686674587311023460817697019880027063017896671597337723715699260293531744572350746148282729164984921467220958477080807393702351009002335240192 - (15074133275557997954983609417318330925227979520362582876192460045075031738258513569742136163527114434998320299444554660323263103165556382799 : Int) * 12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295) * (758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760 : Int) = (128622200128334983414796310291707275408558532618333276528219119969370676098465283333625024980762569281522102595019390149254479845401875829110284311908452243 : Int) * 12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295 * 656466815018686674587311023460817697019880027063017896671597337723715699260293531744572350746148282729164984921467220958477080807393702351009002335240192 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogP6) / ((1 : Rat) - (q11EdgeS005G038082F04LogY ^ 2))))) = N3.frac (128622200128334983414796310291707275408558532618333276528219119969370676098465283333625024980762569281522102595019390149254479845401875829110284311908452243) (758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G038082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (72309414992006598391374991616939968114658492208269660058564655787552989258350279728410822402172209410875850447110618611053564866308186170140781182976000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((128622200128334983414796310291707275408558532618333276528219119969370676098465283333625024980762569281522102595019390149254479845401875829110284311908452243 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760) * (72309414992006598391374991616939968114658492208269660058564655787552989258350279728410822402172209410875850447110618611053564866308186170140781182976000000000000000000000 : Int) = (212750637396799430504253350569981682832303404465110562450924469410367758320050811423831665337489656294414539956211976816206076913748458852059420427515681019443800402711843 : Int) * 758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogP6) / ((1 : Rat) - (q11EdgeS005G038082F04LogY ^ 2))))) + ((q11EdgeS005G038082F04LogK : Rat) * L2.lo)) = N3.frac (212750637396799430504253350569981682832303404465110562450924469410367758320050811423831665337489656294414539956211976816206076913748458852059420427515681019443800402711843) (72309414992006598391374991616939968114658492208269660058564655787552989258350279728410822402172209410875850447110618611053564866308186170140781182976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (656466815018686674587311023460817697019880027063017896671597337723715699260293531744572350746148282729164984921467220958477080807393702351009002335240192 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2155038382739495951771982808563080409043945549612880159435791422850024055264307834102206568378878211447906199163795812825937783043496 : Int) * 656466815018686674587311023460817697019880027063017896671597337723715699260293531744572350746148282729164984921467220958477080807393702351009002335240192 + (15074133275557997954983609417318330925227979520362582876192460045075031738258513569742136163527114434998320299444554660323263103165556382799 : Int) * 12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295) * (758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760 : Int) = (128622200128369804662662849266983287546312537962770553160911157535814680681169406656940402147108673616059850229364236269146196766667222566878596747152717933 : Int) * 12703805526186438887266821536853347753531632028887539568684245568924437018556368229482673533139278692658278967567376624155908373344295 * 656466815018686674587311023460817697019880027063017896671597337723715699260293531744572350746148282729164984921467220958477080807393702351009002335240192 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogP6) / ((1 : Rat) - (q11EdgeS005G038082F04LogY ^ 2))))) = N3.frac (128622200128369804662662849266983287546312537962770553160911157535814680681169406656940402147108673616059850229364236269146196766667222566878596747152717933) (758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1302783770172 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((128622200128369804662662849266983287546312537962770553160911157535814680681169406656940402147108673616059850229364236269146196766667222566878596747152717933 : Int) * 1302783770172 + (1 : Int) * 758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760) * (758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760 : Int) = (128622200128951803908206474084258099592463509561165576393610657372714998339505015946432789845009063011510281954142870332819226390958044007611250668999932013 : Int) * 758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760 * 1302783770172 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogP6) / ((1 : Rat) - (q11EdgeS005G038082F04LogY ^ 2))))) + ((q11EdgeS005G038082F04LogUp - q11EdgeS005G038082F04LogDown) / q11EdgeS005G038082F04LogDown)) = N3.frac (128622200128951803908206474084258099592463509561165576393610657372714998339505015946432789845009063011510281954142870332819226390958044007611250668999932013) (758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G038082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (72309414992006598391374991616939968114658492208269660058564655787552989258350279728410822402172209410875850447110618611053564866308186170140781182976000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((128622200128951803908206474084258099592463509561165576393610657372714998339505015946432789845009063011510281954142870332819226390958044007611250668999932013 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760) * (72309414992006598391374991616939968114658492208269660058564655787552989258350279728410822402172209410875850447110618611053564866308186170140781182976000000000000000000000 : Int) = (212750637396858255090782418608725384444823465373544598479369082211764649429866648550858350231558283637272673617441175772674038108348883307638141518826338394289463625099997 : Int) * 758219171346583109148344232097244440057961431257785670655694925070891632645639029164981065111801266552185557584294640207041028332539726215415397697202421760 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogP6) / ((1 : Rat) - (q11EdgeS005G038082F04LogY ^ 2))))) + ((q11EdgeS005G038082F04LogUp - q11EdgeS005G038082F04LogDown) / q11EdgeS005G038082F04LogDown)) + ((q11EdgeS005G038082F04LogK : Rat) * L2.hi)) = N3.frac (212750637396858255090782418608725384444823465373544598479369082211764649429866648550858350231558283637272673617441175772674038108348883307638141518826338394289463625099997) (72309414992006598391374991616939968114658492208269660058564655787552989258350279728410822402172209410875850447110618611053564866308186170140781182976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (72309414992006598391374991616939968114658492208269660058564655787552989258350279728410822402172209410875850447110618611053564866308186170140781182976000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3235011646275 : Int) * 72309414992006598391374991616939968114658492208269660058564655787552989258350279728410822402172209410875850447110618611053564866308186170140781182976000000000000000000000 ≤ (212750637396799430504253350569981682832303404465110562450924469410367758320050811423831665337489656294414539956211976816206076913748458852059420427515681019443800402711843 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (212750637396799430504253350569981682832303404465110562450924469410367758320050811423831665337489656294414539956211976816206076913748458852059420427515681019443800402711843 : Int) * 1099511627776 < ((3235011646275 : Int)+1) * 72309414992006598391374991616939968114658492208269660058564655787552989258350279728410822402172209410875850447110618611053564866308186170140781182976000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogP6) / ((1 : Rat) - (q11EdgeS005G038082F04LogY ^ 2))))) + ((q11EdgeS005G038082F04LogK : Rat) * L2.lo))) = N3.frac (3235011646275) 1099511627776 := root129_rdn_cert (3235011646275 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (72309414992006598391374991616939968114658492208269660058564655787552989258350279728410822402172209410875850447110618611053564866308186170140781182976000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3235011646277 : Int)-1) * 72309414992006598391374991616939968114658492208269660058564655787552989258350279728410822402172209410875850447110618611053564866308186170140781182976000000000000000000000 < (212750637396858255090782418608725384444823465373544598479369082211764649429866648550858350231558283637272673617441175772674038108348883307638141518826338394289463625099997 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (212750637396858255090782418608725384444823465373544598479369082211764649429866648550858350231558283637272673617441175772674038108348883307638141518826338394289463625099997 : Int) * 1099511627776 ≤ (3235011646277 : Int) * 72309414992006598391374991616939968114658492208269660058564655787552989258350279728410822402172209410875850447110618611053564866308186170140781182976000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogP6) / ((1 : Rat) - (q11EdgeS005G038082F04LogY ^ 2))))) + ((q11EdgeS005G038082F04LogUp - q11EdgeS005G038082F04LogDown) / q11EdgeS005G038082F04LogDown)) + ((q11EdgeS005G038082F04LogK : Rat) * L2.hi))) = N3.frac (3235011646277) 1099511627776 := root129_rup_cert (3235011646277 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G038082F04LogPositive.lo = N3.frac (3235011646275) (1099511627776) := by simp only [q11EdgeS005G038082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G038082F04LogPositive.hi = N3.frac (3235011646277) (1099511627776) := by simp only [q11EdgeS005G038082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3235011646275 : Int) * 1099511627776 = (3235011646275 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogP6) / ((1 : Rat) - (q11EdgeS005G038082F04LogY ^ 2))))) + ((q11EdgeS005G038082F04LogK : Rat) * L2.lo))) = q11EdgeS005G038082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3235011646277 : Int) * 1099511627776 = (3235011646277 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082F04LogY * q11EdgeS005G038082F04LogP6) / ((1 : Rat) - (q11EdgeS005G038082F04LogY ^ 2))))) + ((q11EdgeS005G038082F04LogUp - q11EdgeS005G038082F04LogDown) / q11EdgeS005G038082F04LogDown)) + ((q11EdgeS005G038082F04LogK : Rat) * L2.hi))) = q11EdgeS005G038082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G038082F04LogValue : QI := ⟨((3235011646275 : Rat) / 1099511627776), ((3235011646277 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082F04LogValue_exact : logI q11EdgeS005G038082F04LogArgument = q11EdgeS005G038082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082F04LogArgument q11EdgeS005G038082F04LogK q11EdgeS005G038082F04LogPositive q11EdgeS005G038082F04LogValue q11EdgeS005G038082F04LogK_exact q11EdgeS005G038082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F04LogArgument = N3.frac (16139137247638340991800126675213296908496288049321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 851310165217739393686262233285359973758025000000 < (16139137247638340991800126675213296908496288049321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082F04LogPositive.lo = N3.frac (3235011646275) (1099511627776) := by simp only [q11EdgeS005G038082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082F04LogPositive.hi = N3.frac (3235011646277) (1099511627776) := by simp only [q11EdgeS005G038082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082F04LogValue.lo = N3.frac (3235011646275) (1099511627776) := by simp only [q11EdgeS005G038082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082F04LogValue.hi = N3.frac (3235011646277) (1099511627776) := by simp only [q11EdgeS005G038082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3235011646275 : Int) * 1099511627776 = (3235011646275 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082F04LogPositive.lo = q11EdgeS005G038082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3235011646277 : Int) * 1099511627776 = (3235011646277 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082F04LogPositive.hi = q11EdgeS005G038082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082F04AtanMagnitude : Rat := ((4016602701169741697614861 : Rat) / 77717363531425000000000)
def q11EdgeS005G038082F04AtanReduced : Rat := ((77717363531425000000000 : Rat) / 4016602701169741697614861)
def q11EdgeS005G038082F04AtanRatio : Rat := ((77717363531425000000000 : Rat) / 4016602701169741697614861)
def q11EdgeS005G038082F04AtanDown : Rat := ((10637241375 : Rat) / 549755813888)
def q11EdgeS005G038082F04AtanUp : Rat := ((21274482751 : Rat) / 1099511627776)
def q11EdgeS005G038082F04AtanIndex : Nat := 0
theorem q11EdgeS005G038082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082F04AtanArgument = q11EdgeS005G038082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082F04AtanArgument = N3.frac (4016602701169741697614861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 77717363531425000000000 ≤ (4016602701169741697614861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G038082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G038082F04AtanMagnitude = N3.frac (4016602701169741697614861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4016602701169741697614861 : Int) * 77717363531425000000000 = (4016602701169741697614861 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G038082F04AtanArgument = q11EdgeS005G038082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G038082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082F04AtanMagnitude = q11EdgeS005G038082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G038082F04AtanMagnitude = N3.frac (4016602701169741697614861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77717363531425000000000 < (4016602701169741697614861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4016602701169741697614861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4016602701169741697614861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77717363531425000000000 * (4016602701169741697614861 : Int) = (77717363531425000000000 : Int) * 1 * (4016602701169741697614861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082F04AtanMagnitude) = N3.frac (77717363531425000000000) (4016602701169741697614861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082F04AtanReduced = N3.frac (77717363531425000000000) (4016602701169741697614861) := by simp only [q11EdgeS005G038082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4016602701169741697614861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4016602701169741697614861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77717363531425000000000 : Int) * 4016602701169741697614861 = (77717363531425000000000 : Int) * 4016602701169741697614861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082F04AtanMagnitude) = q11EdgeS005G038082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082F04AtanIndex_exact : atIdx q11EdgeS005G038082F04AtanReduced = q11EdgeS005G038082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G038082F04AtanReduced = N3.frac (77717363531425000000000) (4016602701169741697614861) := by simp only [q11EdgeS005G038082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4016602701169741697614861 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (77717363531425000000000 : Int) * 8 < (1 : Int) * 4016602701169741697614861 := by decide +kernel
  have hBridge13 : q11EdgeS005G038082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G038082F04AtanIndex]
theorem q11EdgeS005G038082F04AtanRatio_exact : (q11EdgeS005G038082F04AtanReduced - (q11EdgeS005G038082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082F04AtanReduced * ((q11EdgeS005G038082F04AtanIndex : Rat) / 4)) = q11EdgeS005G038082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G038082F04AtanReduced = N3.frac (77717363531425000000000) (4016602701169741697614861) := by simp only [q11EdgeS005G038082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G038082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G038082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4016602701169741697614861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4016602701169741697614861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77717363531425000000000 : Int) * 1 - (0 : Int) * 4016602701169741697614861) * (4016602701169741697614861 : Int) = (77717363531425000000000 : Int) * 4016602701169741697614861 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082F04AtanReduced - ((q11EdgeS005G038082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (77717363531425000000000) (4016602701169741697614861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4016602701169741697614861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77717363531425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4016602701169741697614861 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082F04AtanReduced * ((q11EdgeS005G038082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082F04AtanReduced * ((q11EdgeS005G038082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4016602701169741697614861 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4016602701169741697614861 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (77717363531425000000000 : Int) * 1 * (4016602701169741697614861 : Int) = (77717363531425000000000 : Int) * 4016602701169741697614861 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082F04AtanReduced - ((q11EdgeS005G038082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082F04AtanReduced * ((q11EdgeS005G038082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (77717363531425000000000) (4016602701169741697614861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082F04AtanRatio = N3.frac (77717363531425000000000) (4016602701169741697614861) := by simp only [q11EdgeS005G038082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4016602701169741697614861 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4016602701169741697614861 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (77717363531425000000000 : Int) * 4016602701169741697614861 = (77717363531425000000000 : Int) * 4016602701169741697614861 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082F04AtanReduced - ((q11EdgeS005G038082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082F04AtanReduced * ((q11EdgeS005G038082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082F04AtanDown_exact : rdn q11EdgeS005G038082F04AtanRatio = q11EdgeS005G038082F04AtanDown := by
  have hBridge1 : q11EdgeS005G038082F04AtanRatio = N3.frac (77717363531425000000000) (4016602701169741697614861) := by simp only [q11EdgeS005G038082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4016602701169741697614861 : Nat) := by decide +kernel
  have hInt3 : (21274482750 : Int) * 4016602701169741697614861 ≤ (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 < ((21274482750 : Int)+1) * 4016602701169741697614861 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082F04AtanRatio) = N3.frac (21274482750) 1099511627776 := root129_rdn_cert (21274482750 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (21274482750 : Int) * 549755813888 = (10637241375 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082F04AtanRatio) = q11EdgeS005G038082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082F04AtanUp_exact : rup q11EdgeS005G038082F04AtanRatio = q11EdgeS005G038082F04AtanUp := by
  have hBridge1 : q11EdgeS005G038082F04AtanRatio = N3.frac (77717363531425000000000) (4016602701169741697614861) := by simp only [q11EdgeS005G038082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4016602701169741697614861 : Nat) := by decide +kernel
  have hInt3 : ((21274482751 : Int)-1) * 4016602701169741697614861 < (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 ≤ (21274482751 : Int) * 4016602701169741697614861 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082F04AtanRatio) = N3.frac (21274482751) 1099511627776 := root129_rup_cert (21274482751 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082F04AtanUp = N3.frac (21274482751) (1099511627776) := by simp only [q11EdgeS005G038082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (21274482751 : Int) * 1099511627776 = (21274482751 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082F04AtanRatio) = q11EdgeS005G038082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082F04AtanH0 : Rat := ((194148860151367226720757812739242328454809232983827839497794568926548252440048109150668505546119767919146070090880754873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS005G038082F04AtanH1 : Rat := ((642320571732510722544175301796957865320558491102188842617655337305574911721861578947532496714517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS005G038082F04AtanH2 : Rat := ((2125169580118730824584057346549857574079459750297354529901743416584011293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G038082F04AtanH3 : Rat := ((1004489884431132368564907590666615943655025857671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G038082F04AtanH4 : Rat := ((3323527645803600123426359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G038082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082F04AtanP1 : Rat := ((113150904070011890625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G038082F04AtanP2 : Rat := ((12803127091861033434837414828886962890625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G038082F04AtanP3 : Rat := ((1448685405367338109139427581450870316546459011386871337890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G038082F04AtanP4 : Rat := ((163920063330345963273388756528163524611644606550480601650276937544345855712890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G038082F04AtanP5 : Rat := ((18547703361042249922261991768704364864788375575136159506376133757417657114881836809217929840087890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G038082F04AtanP6 : Rat := ((2098689403724328739956108981030779113501822755891833035772507567519684474845606980514344512900584959425032138824462890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G038082F04AtanH6_exact : hsum (-q11EdgeS005G038082F04AtanDown ^ 2) 6 0 = q11EdgeS005G038082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge8 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (-113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082F04AtanH5_exact : hsum (-q11EdgeS005G038082F04AtanDown ^ 2) 5 1 = q11EdgeS005G038082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge8 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (-113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-113150904070011890625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH6)) = q11EdgeS005G038082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F04AtanDown ^ 2) 5 0 q11EdgeS005G038082F04AtanH6 q11EdgeS005G038082F04AtanH5 q11EdgeS005G038082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_06c9e338f03b4895 : q11EdgeS005G038082F04AtanH4 = N3.frac (3323527645803600123426359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanH4_exact : hsum (-q11EdgeS005G038082F04AtanDown ^ 2) 4 2 = q11EdgeS005G038082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge8 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (-113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F04AtanH4 = N3.frac (3323527645803600123426359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_06c9e338f03b4895
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-113150904070011890625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-113150904070011890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH5) = N3.frac (-113150904070011890625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-113150904070011890625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323527645803600123426359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH5)) = N3.frac (3323527645803600123426359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323527645803600123426359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323527645803600123426359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH5)) = q11EdgeS005G038082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F04AtanDown ^ 2) 4 1 q11EdgeS005G038082F04AtanH5 q11EdgeS005G038082F04AtanH4 q11EdgeS005G038082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2fba317a147406a6 : q11EdgeS005G038082F04AtanH3 = N3.frac (1004489884431132368564907590666615943655025857671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanH3_exact : hsum (-q11EdgeS005G038082F04AtanDown ^ 2) 3 3 = q11EdgeS005G038082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge8 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (-113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F04AtanH3 = N3.frac (1004489884431132368564907590666615943655025857671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fba317a147406a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F04AtanH4 = N3.frac (3323527645803600123426359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_06c9e338f03b4895
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-113150904070011890625 : Int) * (3323527645803600123426359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-41784461980483957160818832261233194061109375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH4) = N3.frac (-41784461980483957160818832261233194061109375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-41784461980483957160818832261233194061109375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004489884431132368564907590666615943655025857671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH4)) = N3.frac (1004489884431132368564907590666615943655025857671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004489884431132368564907590666615943655025857671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004489884431132368564907590666615943655025857671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH4)) = q11EdgeS005G038082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F04AtanDown ^ 2) 3 2 q11EdgeS005G038082F04AtanH4 q11EdgeS005G038082F04AtanH3 q11EdgeS005G038082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_69eb7e2427e026fd : q11EdgeS005G038082F04AtanH2 = N3.frac (2125169580118730824584057346549857574079459750297354529901743416584011293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanH2_exact : hsum (-q11EdgeS005G038082F04AtanDown ^ 2) 2 4 = q11EdgeS005G038082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge8 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (-113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F04AtanH2 = N3.frac (2125169580118730824584057346549857574079459750297354529901743416584011293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_69eb7e2427e026fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F04AtanH3 = N3.frac (1004489884431132368564907590666615943655025857671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fba317a147406a6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-113150904070011890625 : Int) * (1004489884431132368564907590666615943655025857671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-113658938552564389169491806293253055096362626224905817662808869234375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH3) = N3.frac (-113658938552564389169491806293253055096362626224905817662808869234375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-113658938552564389169491806293253055096362626224905817662808869234375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125169580118730824584057346549857574079459750297354529901743416584011293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH3)) = N3.frac (2125169580118730824584057346549857574079459750297354529901743416584011293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125169580118730824584057346549857574079459750297354529901743416584011293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125169580118730824584057346549857574079459750297354529901743416584011293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH3)) = q11EdgeS005G038082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F04AtanDown ^ 2) 2 3 q11EdgeS005G038082F04AtanH3 q11EdgeS005G038082F04AtanH2 q11EdgeS005G038082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c521f003a39689d : q11EdgeS005G038082F04AtanH1 = N3.frac (642320571732510722544175301796957865320558491102188842617655337305574911721861578947532496714517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanH1_exact : hsum (-q11EdgeS005G038082F04AtanDown ^ 2) 1 5 = q11EdgeS005G038082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge8 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (-113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F04AtanH1 = N3.frac (642320571732510722544175301796957865320558491102188842617655337305574911721861578947532496714517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4c521f003a39689d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F04AtanH2 = N3.frac (2125169580118730824584057346549857574079459750297354529901743416584011293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_69eb7e2427e026fd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-113150904070011890625 : Int) * (2125169580118730824584057346549857574079459750297354529901743416584011293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-48092971858504392067440253950910549928742837632707780992757099067371724365570496353856165625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH2) = N3.frac (-48092971858504392067440253950910549928742837632707780992757099067371724365570496353856165625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-48092971858504392067440253950910549928742837632707780992757099067371724365570496353856165625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642320571732510722544175301796957865320558491102188842617655337305574911721861578947532496714517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH2)) = N3.frac (642320571732510722544175301796957865320558491102188842617655337305574911721861578947532496714517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642320571732510722544175301796957865320558491102188842617655337305574911721861578947532496714517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642320571732510722544175301796957865320558491102188842617655337305574911721861578947532496714517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH2)) = q11EdgeS005G038082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F04AtanDown ^ 2) 1 4 q11EdgeS005G038082F04AtanH2 q11EdgeS005G038082F04AtanH1 q11EdgeS005G038082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_65be0f24760aa456 : q11EdgeS005G038082F04AtanH0 = N3.frac (194148860151367226720757812739242328454809232983827839497794568926548252440048109150668505546119767919146070090880754873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanH0_exact : hsum (-q11EdgeS005G038082F04AtanDown ^ 2) 0 6 = q11EdgeS005G038082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge8 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (-113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F04AtanH0 = N3.frac (194148860151367226720757812739242328454809232983827839497794568926548252440048109150668505546119767919146070090880754873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_65be0f24760aa456
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F04AtanH1 = N3.frac (642320571732510722544175301796957865320558491102188842617655337305574911721861578947532496714517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4c521f003a39689d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-113150904070011890625 : Int) * (642320571732510722544175301796957865320558491102188842617655337305574911721861578947532496714517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-24226384464766837353296874265400376623722141025881681854620969574664449890144742380998557953096358748992645351234375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH1) = N3.frac (-24226384464766837353296874265400376623722141025881681854620969574664449890144742380998557953096358748992645351234375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-24226384464766837353296874265400376623722141025881681854620969574664449890144742380998557953096358748992645351234375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194148860151367226720757812739242328454809232983827839497794568926548252440048109150668505546119767919146070090880754873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH1)) = N3.frac (194148860151367226720757812739242328454809232983827839497794568926548252440048109150668505546119767919146070090880754873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194148860151367226720757812739242328454809232983827839497794568926548252440048109150668505546119767919146070090880754873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194148860151367226720757812739242328454809232983827839497794568926548252440048109150668505546119767919146070090880754873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082F04AtanDown ^ 2)) * q11EdgeS005G038082F04AtanH1)) = q11EdgeS005G038082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F04AtanDown ^ 2) 0 5 q11EdgeS005G038082F04AtanH1 q11EdgeS005G038082F04AtanH0 q11EdgeS005G038082F04AtanH1_exact hBridge33
theorem q11EdgeS005G038082F04AtanP0_exact : (q11EdgeS005G038082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G038082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_33510f860e837f74 : q11EdgeS005G038082F04AtanP1 = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanP1_exact : (q11EdgeS005G038082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G038082F04AtanP1 = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_33510f860e837f74
  have hBridge2 : q11EdgeS005G038082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge10 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (113150904070011890625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F04AtanP0 * (q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113150904070011890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (113150904070011890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F04AtanP0 * (q11EdgeS005G038082F04AtanDown ^ 2)) = q11EdgeS005G038082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F04AtanDown ^ 2) 0 q11EdgeS005G038082F04AtanP0 q11EdgeS005G038082F04AtanP1 q11EdgeS005G038082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ff1770d38624d70d : q11EdgeS005G038082F04AtanP2 = N3.frac (12803127091861033434837414828886962890625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanP2_exact : (q11EdgeS005G038082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G038082F04AtanP2 = N3.frac (12803127091861033434837414828886962890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ff1770d38624d70d
  have hBridge2 : q11EdgeS005G038082F04AtanP1 = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_33510f860e837f74
  have hBridge3 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge10 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113150904070011890625 : Int) * (113150904070011890625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12803127091861033434837414828886962890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F04AtanP1 * (q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (12803127091861033434837414828886962890625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12803127091861033434837414828886962890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12803127091861033434837414828886962890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F04AtanP1 * (q11EdgeS005G038082F04AtanDown ^ 2)) = q11EdgeS005G038082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F04AtanDown ^ 2) 1 q11EdgeS005G038082F04AtanP1 q11EdgeS005G038082F04AtanP2 q11EdgeS005G038082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f24d6c813b35f563 : q11EdgeS005G038082F04AtanP3 = N3.frac (1448685405367338109139427581450870316546459011386871337890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanP3_exact : (q11EdgeS005G038082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G038082F04AtanP3 = N3.frac (1448685405367338109139427581450870316546459011386871337890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f24d6c813b35f563
  have hBridge2 : q11EdgeS005G038082F04AtanP2 = N3.frac (12803127091861033434837414828886962890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ff1770d38624d70d
  have hBridge3 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge10 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12803127091861033434837414828886962890625 : Int) * (113150904070011890625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1448685405367338109139427581450870316546459011386871337890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F04AtanP2 * (q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (1448685405367338109139427581450870316546459011386871337890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1448685405367338109139427581450870316546459011386871337890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1448685405367338109139427581450870316546459011386871337890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F04AtanP2 * (q11EdgeS005G038082F04AtanDown ^ 2)) = q11EdgeS005G038082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F04AtanDown ^ 2) 2 q11EdgeS005G038082F04AtanP2 q11EdgeS005G038082F04AtanP3 q11EdgeS005G038082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a0d20f419e298638 : q11EdgeS005G038082F04AtanP4 = N3.frac (163920063330345963273388756528163524611644606550480601650276937544345855712890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanP4_exact : (q11EdgeS005G038082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G038082F04AtanP4 = N3.frac (163920063330345963273388756528163524611644606550480601650276937544345855712890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a0d20f419e298638
  have hBridge2 : q11EdgeS005G038082F04AtanP3 = N3.frac (1448685405367338109139427581450870316546459011386871337890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f24d6c813b35f563
  have hBridge3 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge10 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1448685405367338109139427581450870316546459011386871337890625 : Int) * (113150904070011890625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (163920063330345963273388756528163524611644606550480601650276937544345855712890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F04AtanP3 * (q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (163920063330345963273388756528163524611644606550480601650276937544345855712890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163920063330345963273388756528163524611644606550480601650276937544345855712890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (163920063330345963273388756528163524611644606550480601650276937544345855712890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F04AtanP3 * (q11EdgeS005G038082F04AtanDown ^ 2)) = q11EdgeS005G038082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F04AtanDown ^ 2) 3 q11EdgeS005G038082F04AtanP3 q11EdgeS005G038082F04AtanP4 q11EdgeS005G038082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_13af1ea14b72e0ff : q11EdgeS005G038082F04AtanP5 = N3.frac (18547703361042249922261991768704364864788375575136159506376133757417657114881836809217929840087890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanP5_exact : (q11EdgeS005G038082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G038082F04AtanP5 = N3.frac (18547703361042249922261991768704364864788375575136159506376133757417657114881836809217929840087890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_13af1ea14b72e0ff
  have hBridge2 : q11EdgeS005G038082F04AtanP4 = N3.frac (163920063330345963273388756528163524611644606550480601650276937544345855712890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a0d20f419e298638
  have hBridge3 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge10 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163920063330345963273388756528163524611644606550480601650276937544345855712890625 : Int) * (113150904070011890625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18547703361042249922261991768704364864788375575136159506376133757417657114881836809217929840087890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F04AtanP4 * (q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (18547703361042249922261991768704364864788375575136159506376133757417657114881836809217929840087890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18547703361042249922261991768704364864788375575136159506376133757417657114881836809217929840087890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18547703361042249922261991768704364864788375575136159506376133757417657114881836809217929840087890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F04AtanP4 * (q11EdgeS005G038082F04AtanDown ^ 2)) = q11EdgeS005G038082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F04AtanDown ^ 2) 4 q11EdgeS005G038082F04AtanP4 q11EdgeS005G038082F04AtanP5 q11EdgeS005G038082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_212f9a0d5b243d2c : q11EdgeS005G038082F04AtanP6 = N3.frac (2098689403724328739956108981030779113501822755891833035772507567519684474845606980514344512900584959425032138824462890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanP6_exact : (q11EdgeS005G038082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G038082F04AtanP6 = N3.frac (2098689403724328739956108981030779113501822755891833035772507567519684474845606980514344512900584959425032138824462890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_212f9a0d5b243d2c
  have hBridge2 : q11EdgeS005G038082F04AtanP5 = N3.frac (18547703361042249922261991768704364864788375575136159506376133757417657114881836809217929840087890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_13af1ea14b72e0ff
  have hBridge3 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10637241375 : Int) * (10637241375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (113150904070011890625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F04AtanDown ^ 2) = (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanDown) := pow_two q11EdgeS005G038082F04AtanDown
  have hBridge10 : (q11EdgeS005G038082F04AtanDown ^ 2) = N3.frac (113150904070011890625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18547703361042249922261991768704364864788375575136159506376133757417657114881836809217929840087890625 : Int) * (113150904070011890625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2098689403724328739956108981030779113501822755891833035772507567519684474845606980514344512900584959425032138824462890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F04AtanP5 * (q11EdgeS005G038082F04AtanDown ^ 2)) = N3.frac (2098689403724328739956108981030779113501822755891833035772507567519684474845606980514344512900584959425032138824462890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2098689403724328739956108981030779113501822755891833035772507567519684474845606980514344512900584959425032138824462890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2098689403724328739956108981030779113501822755891833035772507567519684474845606980514344512900584959425032138824462890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F04AtanP5 * (q11EdgeS005G038082F04AtanDown ^ 2)) = q11EdgeS005G038082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F04AtanDown ^ 2) 5 q11EdgeS005G038082F04AtanP5 q11EdgeS005G038082F04AtanP6 q11EdgeS005G038082F04AtanP5_exact hBridge19
def q11EdgeS005G038082F04AtanSeries : QI := ⟨((8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125 : Rat) / (1001 * 2 ^ 507)), ((8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS005G038082F04AtanShifted : QI := ⟨((8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125 : Rat) / (1001 * 2 ^ 507)), ((8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS005G038082F04AtanPositive : QI := ⟨((62055412785507263440817114573410456266877526360711302723359595417502896613631603558135229667426626243295581724314970445910832342860727088723488583718172332697255234733469 : Rat) / (95462799072265625 * 2 ^ 507)), ((62055412785543641719168429264624746923007926771981181570228582198178903002148088804100485190724190236695811207588727244756043488748271336489951120812202016402173560912483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS005G038082F04AtanValue : QI := ⟨((426459249445 : Rat) / 274877906944), ((852918498891 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3a7cfb8ecf8707da : q11EdgeS005G038082F04AtanSeries.lo = N3.frac (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d480d7480d693f10 : q11EdgeS005G038082F04AtanSeries.hi = N3.frac (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanSeries_exact : atser q11EdgeS005G038082F04AtanRatio = q11EdgeS005G038082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082F04AtanRatio q11EdgeS005G038082F04AtanDown q11EdgeS005G038082F04AtanUp q11EdgeS005G038082F04AtanH0 q11EdgeS005G038082F04AtanP6 q11EdgeS005G038082F04AtanSeries
    q11EdgeS005G038082F04AtanDown_exact q11EdgeS005G038082F04AtanUp_exact q11EdgeS005G038082F04AtanH0_exact q11EdgeS005G038082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F04AtanDown = N3.frac (10637241375) (549755813888) := by simp only [q11EdgeS005G038082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082F04AtanUp = N3.frac (21274482751) (1099511627776) := by simp only [q11EdgeS005G038082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082F04AtanH0 = N3.frac (194148860151367226720757812739242328454809232983827839497794568926548252440048109150668505546119767919146070090880754873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_65be0f24760aa456
  have hBridge7 : q11EdgeS005G038082F04AtanP6 = N3.frac (2098689403724328739956108981030779113501822755891833035772507567519684474845606980514344512900584959425032138824462890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_212f9a0d5b243d2c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (10637241375 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (10637241375 : Int) * (194148860151367226720757812739242328454809232983827839497794568926548252440048109150668505546119767919146070090880754873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (2065208288111212226893050577024370582390836590827588200182799609835768406789224453648007136104602166014938231439366775926308470375 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanH0) = N3.frac (2065208288111212226893050577024370582390836590827588200182799609835768406789224453648007136104602166014938231439366775926308470375) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10637241375 : Int) * (2098689403724328739956108981030779113501822755891833035772507567519684474845606980514344512900584959425032138824462890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (22324265758570508766762738137029693734627410156889131392711172584720993822772837310116004233630323592098648077808320522308349609375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanP6) = N3.frac (22324265758570508766762738137029693734627410156889131392711172584720993822772837310116004233630323592098648077808320522308349609375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (22324265758570508766762738137029693734627410156889131392711172584720993822772837310116004233630323592098648077808320522308349609375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (22324265758570508766762738137029693734627410156889131392711172584720993822772837310116004233630323592098648077808320522308349609375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanP6) / (13 : Rat)) = N3.frac (22324265758570508766762738137029693734627410156889131392711172584720993822772837310116004233630323592098648077808320522308349609375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((2065208288111212226893050577024370582390836590827588200182799609835768406789224453648007136104602166014938231439366775926308470375 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (22324265758570508766762738137029693734627410156889131392711172584720993822772837310116004233630323592098648077808320522308349609375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanH0) - ((q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanP6) / (13 : Rat))) = N3.frac (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((2065208288111212226893050577024370582390836590827588200182799609835768406789224453648007136104602166014938231439366775926308470375 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (22324265758570508766762738137029693734627410156889131392711172584720993822772837310116004233630323592098648077808320522308349609375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (8114221772734260528144061687198040665437377565654141100679174736519219505974001096128575329463886260849514183564117289432605459845435185296528967452913875 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanH0) + ((q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanP6) / (13 : Rat))) = N3.frac (8114221772734260528144061687198040665437377565654141100679174736519219505974001096128575329463886260849514183564117289432605459845435185296528967452913875) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((21274482751 : Int) * 549755813888 - (10637241375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082F04AtanUp - q11EdgeS005G038082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((8114221772734260528144061687198040665437377565654141100679174736519219505974001096128575329463886260849514183564117289432605459845435185296528967452913875 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanH0) + ((q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G038082F04AtanUp - q11EdgeS005G038082F04AtanDown)) = N3.frac (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G038082F04AtanSeries.lo = N3.frac (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a7cfb8ecf8707da
  have hBridge52 : q11EdgeS005G038082F04AtanSeries.hi = N3.frac (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d480d7480d693f10
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanH0) - ((q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanP6) / (13 : Rat))) = q11EdgeS005G038082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanH0) + ((q11EdgeS005G038082F04AtanDown * q11EdgeS005G038082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G038082F04AtanUp - q11EdgeS005G038082F04AtanDown)) = q11EdgeS005G038082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6644f5ea83b6d2ac : q11EdgeS005G038082F04AtanShifted.lo = N3.frac (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c80361ea91f604ad : q11EdgeS005G038082F04AtanShifted.hi = N3.frac (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanShifted_exact : atanS q11EdgeS005G038082F04AtanReduced = q11EdgeS005G038082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082F04AtanReduced q11EdgeS005G038082F04AtanRatio q11EdgeS005G038082F04AtanIndex q11EdgeS005G038082F04AtanSeries q11EdgeS005G038082F04AtanShifted
    q11EdgeS005G038082F04AtanIndex_exact q11EdgeS005G038082F04AtanRatio_exact q11EdgeS005G038082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F04AtanSeries.lo = N3.frac (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a7cfb8ecf8707da
  have hBridge5 : q11EdgeS005G038082F04AtanSeries.hi = N3.frac (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d480d7480d693f10
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G038082F04AtanSeries.lo) = N3.frac (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G038082F04AtanSeries.hi) = N3.frac (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G038082F04AtanShifted.lo = N3.frac (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6644f5ea83b6d2ac
  have hBridge17 : q11EdgeS005G038082F04AtanShifted.hi = N3.frac (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c80361ea91f604ad
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G038082F04AtanSeries.lo) = q11EdgeS005G038082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G038082F04AtanSeries.hi) = q11EdgeS005G038082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G038082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9171349126e31c51 : q11EdgeS005G038082F04AtanPositive.lo = N3.frac (62055412785507263440817114573410456266877526360711302723359595417502896613631603558135229667426626243295581724314970445910832342860727088723488583718172332697255234733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08e52e413138254d : q11EdgeS005G038082F04AtanPositive.hi = N3.frac (62055412785543641719168429264624746923007926771981181570228582198178903002148088804100485190724190236695811207588727244756043488748271336489951120812202016402173560912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G038082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F04AtanPositive_exact : atanP q11EdgeS005G038082F04AtanMagnitude = q11EdgeS005G038082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082F04AtanMagnitude q11EdgeS005G038082F04AtanReduced q11EdgeS005G038082F04AtanShifted q11EdgeS005G038082F04AtanPositive
    q11EdgeS005G038082F04AtanReduced_exact q11EdgeS005G038082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F04AtanMagnitude = N3.frac (4016602701169741697614861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77717363531425000000000 < (4016602701169741697614861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082F04AtanShifted.lo = N3.frac (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6644f5ea83b6d2ac
  have hBridge24 : q11EdgeS005G038082F04AtanShifted.hi = N3.frac (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c80361ea91f604ad
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (8114221773115714422048640327775796869907953673082650224312919380319270301455568126226058897059153156499728473497099071421439447823748591504410751338606803 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62055412785507263440817114573410456266877526360711302723359595417502896613631603558135229667426626243295581724314970445910832342860727088723488583718172332697255234733469 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082F04AtanShifted.hi) = N3.frac (62055412785507263440817114573410456266877526360711302723359595417502896613631603558135229667426626243295581724314970445910832342860727088723488583718172332697255234733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (8114221772734260528140623750271220807087296103981038527844042115355058579739523575550528296415179243903756318912138219599422268041452703936093481613070125 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62055412785543641719168429264624746923007926771981181570228582198178903002148088804100485190724190236695811207588727244756043488748271336489951120812202016402173560912483 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082F04AtanShifted.lo) = N3.frac (62055412785543641719168429264624746923007926771981181570228582198178903002148088804100485190724190236695811207588727244756043488748271336489951120812202016402173560912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082F04AtanPositive.lo = N3.frac (62055412785507263440817114573410456266877526360711302723359595417502896613631603558135229667426626243295581724314970445910832342860727088723488583718172332697255234733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9171349126e31c51
  have hBridge46 : q11EdgeS005G038082F04AtanPositive.hi = N3.frac (62055412785543641719168429264624746923007926771981181570228582198178903002148088804100485190724190236695811207588727244756043488748271336489951120812202016402173560912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08e52e413138254d
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62055412785507263440817114573410456266877526360711302723359595417502896613631603558135229667426626243295581724314970445910832342860727088723488583718172332697255234733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62055412785507263440817114573410456266877526360711302723359595417502896613631603558135229667426626243295581724314970445910832342860727088723488583718172332697255234733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082F04AtanShifted.hi) = q11EdgeS005G038082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62055412785543641719168429264624746923007926771981181570228582198178903002148088804100485190724190236695811207588727244756043488748271336489951120812202016402173560912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62055412785543641719168429264624746923007926771981181570228582198178903002148088804100485190724190236695811207588727244756043488748271336489951120812202016402173560912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082F04AtanShifted.lo) = q11EdgeS005G038082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082F04AtanValue_exact : atanI q11EdgeS005G038082F04AtanArgument = q11EdgeS005G038082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082F04AtanArgument q11EdgeS005G038082F04AtanMagnitude q11EdgeS005G038082F04AtanPositive q11EdgeS005G038082F04AtanValue
    q11EdgeS005G038082F04AtanMagnitude_exact q11EdgeS005G038082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F04AtanArgument = N3.frac (4016602701169741697614861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 77717363531425000000000 ≤ (4016602701169741697614861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G038082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082F04AtanPositive.lo = N3.frac (62055412785507263440817114573410456266877526360711302723359595417502896613631603558135229667426626243295581724314970445910832342860727088723488583718172332697255234733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9171349126e31c51
  have hBridge10 : q11EdgeS005G038082F04AtanPositive.hi = N3.frac (62055412785543641719168429264624746923007926771981181570228582198178903002148088804100485190724190236695811207588727244756043488748271336489951120812202016402173560912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08e52e413138254d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1705836997780 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62055412785507263440817114573410456266877526360711302723359595417502896613631603558135229667426626243295581724314970445910832342860727088723488583718172332697255234733469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8763228354944835406168269743920918966183360249040382906396179854152553847407553935660552706269761271066469824013717093390313705386872103078501212862131749133473697234944 rfl
  have hInt13 : (62055412785507263440817114573410456266877526360711302723359595417502896613631603558135229667426626243295581724314970445910832342860727088723488583718172332697255234733469 : Int) * 1099511627776 < ((1705836997780 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31235111470543909856077859241972962276112278033297359455332026438135409167742339001816905331062148657010160679058641684444482117396712838893933554190668250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS005G038082F04AtanPositive.lo) = N3.frac (1705836997780) 1099511627776 := root129_rdn_cert (1705836997780 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1705836997782 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62055412785543641719168429264624746923007926771981181570228582198178903002148088804100485190724190236695811207588727244756043488748271336489951120812202016402173560912483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8763228575198527870569666113150667237892068125932136777569659466600357433803497758862372267951091549265542641986462392787501987531963622685424747466503023354471207927807 rfl
  have hInt17 : (62055412785543641719168429264624746923007926771981181570228582198178903002148088804100485190724190236695811207588727244756043488748271336489951120812202016402173560912483 : Int) * 1099511627776 ≤ (1705836997782 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31235111250290217391676462872743214004403570156405605584158546825687605581346395178615085769380818378811087861085896385047293835251621319287010019586296976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS005G038082F04AtanPositive.hi) = N3.frac (1705836997782) 1099511627776 := root129_rup_cert (1705836997782 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G038082F04AtanValue.lo = N3.frac (426459249445) (274877906944) := by simp only [q11EdgeS005G038082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G038082F04AtanValue.hi = N3.frac (852918498891) (549755813888) := by simp only [q11EdgeS005G038082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1705836997780 : Int) * 274877906944 = (426459249445 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G038082F04AtanPositive.lo) = q11EdgeS005G038082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1705836997782 : Int) * 549755813888 = (852918498891 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G038082F04AtanPositive.hi) = q11EdgeS005G038082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G038082F04 : EV := ⟨⟨((1199325181073 : Rat) / 549755813888), ((2398650362151 : Rat) / 1099511627776)⟩, ⟨((3235011646275 : Rat) / 2199023255552), ((3235011646277 : Rat) / 2199023255552)⟩, ⟨((426459249445 : Rat) / 274877906944), ((852918498891 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G038082F04AtU_exact : edge q11EdgeS005G038082F04U q11EdgeS005G038082Y = q11EdgeS005G038082F04 := by
  refine q11Edge082_exact q11EdgeS005G038082F04U q11EdgeS005G038082Y q11EdgeS005G038082F04LogArgument q11EdgeS005G038082F04AtanArgument q11EdgeS005G038082F04LogValue q11EdgeS005G038082F04AtanValue q11EdgeS005G038082F04
    q11EdgeS005G038082F04LogArgument_exact q11EdgeS005G038082F04AtanArgument_exact q11EdgeS005G038082F04LogValue_exact q11EdgeS005G038082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F04U = N3.frac (4016602701169741697614861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 922664708991158604445000 ≤ (4016602701169741697614861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G038082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082F04LogValue.lo = N3.frac (3235011646275) (1099511627776) := by simp only [q11EdgeS005G038082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082F04LogValue.hi = N3.frac (3235011646277) (1099511627776) := by simp only [q11EdgeS005G038082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3235011646275 : Int) * (2199023255552 : Int) = (3235011646275 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.lo) = N3.frac (3235011646275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3235011646277 : Int) * (2199023255552 : Int) = (3235011646277 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.hi) = N3.frac (3235011646277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082F04AtanValue.lo = N3.frac (426459249445) (274877906944) := by simp only [q11EdgeS005G038082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082F04AtanValue.hi = N3.frac (852918498891) (549755813888) := by simp only [q11EdgeS005G038082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3235011646275 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1035988390723 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.lo) - (1 : Rat)) = N3.frac (1035988390723) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (156073934780667406148540070625280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4016602701169741697614861 : Int) * (1035988390723 : Int) * (156073934780667406148540070625280000 : Int) = (320088751427576582382585379603025731 : Int) * 922664708991158604445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.lo) - (1 : Rat))) = N3.frac (320088751427576582382585379603025731) (156073934780667406148540070625280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (426459249445 : Int) * (792562950058076671848055046144 : Int) = (103572776626424125535341015625 : Int) * 184532941798231720889 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082F04AtanValue.lo) = N3.frac (103572776626424125535341015625) (792562950058076671848055046144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (156073934780667406148540070625280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((320088751427576582382585379603025731 : Int) * 792562950058076671848055046144 + (103572776626424125535341015625 : Int) * 156073934780667406148540070625280000) * (2028961152148676279931020918128640000 : Int) = (4426300076722141332344082934839334503 : Int) * 156073934780667406148540070625280000 * 792562950058076671848055046144 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F04AtanValue.lo)) = N3.frac (4426300076722141332344082934839334503) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3235011646277 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1035988390725 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.hi) - (1 : Rat)) = N3.frac (1035988390725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (81158446085947051197240836725145600 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4016602701169741697614861 : Int) * (1035988390725 : Int) * (81158446085947051197240836725145600 : Int) = (166446150742661151055037976729382569 : Int) * 922664708991158604445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.hi) - (1 : Rat))) = N3.frac (166446150742661151055037976729382569) (81158446085947051197240836725145600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (852918498891 : Int) * (1585125900116153343696110092288 : Int) = (207145553253091117831717734375 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082F04AtanValue.hi) = N3.frac (207145553253091117831717734375) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (81158446085947051197240836725145600 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (81158446085947051197240836725145600 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((166446150742661151055037976729382569 : Int) * 1585125900116153343696110092288 + (207145553253091117831717734375 : Int) * 81158446085947051197240836725145600) * (81158446085947051197240836725145600 : Int) = (177052003069219416288021924729382569 : Int) * 81158446085947051197240836725145600 * 1585125900116153343696110092288 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F04AtanValue.hi)) = N3.frac (177052003069219416288021924729382569) (81158446085947051197240836725145600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2028961152148676279931020918128640000 : Nat) := by decide +kernel
  have hInt79 : (2398650362146 : Int) * 2028961152148676279931020918128640000 ≤ (4426300076722141332344082934839334503 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (4426300076722141332344082934839334503 : Int) * 1099511627776 < ((2398650362146 : Int)+1) * 2028961152148676279931020918128640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F04AtanValue.lo))) = N3.frac (2398650362146) 1099511627776 := root129_rdn_cert (2398650362146 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (81158446085947051197240836725145600 : Nat) := by decide +kernel
  have hInt83 : ((2398650362151 : Int)-1) * 81158446085947051197240836725145600 < (177052003069219416288021924729382569 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (177052003069219416288021924729382569 : Int) * 1099511627776 ≤ (2398650362151 : Int) * 81158446085947051197240836725145600 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F04AtanValue.hi))) = N3.frac (2398650362151) 1099511627776 := root129_rup_cert (2398650362151 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082F04.g.lo = N3.frac (1199325181073) (549755813888) := by simp only [q11EdgeS005G038082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2398650362146 : Int) * 549755813888 = (1199325181073 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F04AtanValue.lo))) = q11EdgeS005G038082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082F04.g.hi = N3.frac (2398650362151) (1099511627776) := by simp only [q11EdgeS005G038082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2398650362151 : Int) * 1099511627776 = (2398650362151 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F04AtanValue.hi))) = q11EdgeS005G038082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082F04.l.lo = N3.frac (3235011646275) (2199023255552) := by simp only [q11EdgeS005G038082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3235011646275 : Int) * 2199023255552 = (3235011646275 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.lo) = q11EdgeS005G038082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082F04.l.hi = N3.frac (3235011646277) (2199023255552) := by simp only [q11EdgeS005G038082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3235011646277 : Int) * 2199023255552 = (3235011646277 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F04LogValue.hi) = q11EdgeS005G038082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082F04.a.lo = N3.frac (426459249445) (274877906944) := by simp only [q11EdgeS005G038082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (426459249445 : Int) * 274877906944 = (426459249445 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082F04AtanValue.lo = q11EdgeS005G038082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082F04.a.hi = N3.frac (852918498891) (549755813888) := by simp only [q11EdgeS005G038082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (852918498891 : Int) * 549755813888 = (852918498891 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082F04AtanValue.hi = q11EdgeS005G038082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082F04_exact : edge (q11EdgeS005G038082X + frequencyEdge 4) q11EdgeS005G038082Y = q11EdgeS005G038082F04 := by
  rw [q11EdgeS005G038082F04U_exact]
  exact q11EdgeS005G038082F04AtU_exact

end Li2Lean.P0.Q11Data
end
