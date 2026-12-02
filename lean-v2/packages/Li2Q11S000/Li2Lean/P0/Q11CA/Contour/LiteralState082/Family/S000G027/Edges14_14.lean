/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G027.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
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
def q11EdgeS000G027082E0U : Rat := ((751979112137431145969 : Rat) / 312639066994466405000)
def q11EdgeS000G027082E0LogArgument : Rat := ((565700485474024644501615568938352584948961 : Rat) / 97743186211170453044118890673624025000000)
def q11EdgeS000G027082E0AtanArgument : Rat := ((751979112137431145969 : Rat) / 15096369862500000000)
theorem q11EdgeS000G027082E0U_exact : q11EdgeS000G027082X = q11EdgeS000G027082E0U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082E0U = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751979112137431145969 : Int) * 312639066994466405000 = (751979112137431145969 : Int) * 312639066994466405000 := rfl
  have hBridge6 : q11EdgeS000G027082X = q11EdgeS000G027082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G027082E0LogArgument_exact : q11EdgeS000G027082E0U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082E0LogArgument := by
  have hBridge1 : q11EdgeS000G027082E0U = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hInt2 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751979112137431145969 : Int) * (751979112137431145969 : Int) * (97743186211170453044118890673624025000000 : Int) = (565472585090999246232709318938352584948961 : Int) * 312639066994466405000 * 312639066994466405000 := rfl
  have hBridge6 : (q11EdgeS000G027082E0U * q11EdgeS000G027082E0U) = N3.frac (565472585090999246232709318938352584948961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0U ^ 2) = (q11EdgeS000G027082E0U * q11EdgeS000G027082E0U) := pow_two q11EdgeS000G027082E0U
  have hBridge8 : (q11EdgeS000G027082E0U ^ 2) = N3.frac (565472585090999246232709318938352584948961) (97743186211170453044118890673624025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt10 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019273972500000 : Int) * (3019273972500000 : Int) * (3909727448446818121764755626944961 : Int) = (9116015321015930756250000000000 : Int) * 62527813398893281 * 62527813398893281 := rfl
  have hBridge14 : (q11EdgeS000G027082Y * q11EdgeS000G027082Y) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G027082Y ^ 2) = (q11EdgeS000G027082Y * q11EdgeS000G027082Y) := pow_two q11EdgeS000G027082Y
  have hBridge16 : (q11EdgeS000G027082Y ^ 2) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := hBridge15.trans hBridge14
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((565472585090999246232709318938352584948961 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 97743186211170453044118890673624025000000) * (97743186211170453044118890673624025000000 : Int) = (565700485474024644501615568938352584948961 : Int) * 97743186211170453044118890673624025000000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082E0U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (565700485474024644501615568938352584948961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082E0LogArgument = N3.frac (565700485474024644501615568938352584948961) (97743186211170453044118890673624025000000) := rfl
  have hInt23 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565700485474024644501615568938352584948961 : Int) * 97743186211170453044118890673624025000000 = (565700485474024644501615568938352584948961 : Int) * 97743186211170453044118890673624025000000 := rfl
  have hBridge26 : ((q11EdgeS000G027082E0U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082E0AtanArgument_exact : q11EdgeS000G027082E0U / q11EdgeS000G027082Y = q11EdgeS000G027082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G027082E0U = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751979112137431145969 : Int) * 62527813398893281 * (15096369862500000000 : Int) = (751979112137431145969 : Int) * 312639066994466405000 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082E0U / q11EdgeS000G027082Y) = N3.frac (751979112137431145969) (15096369862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082E0AtanArgument = N3.frac (751979112137431145969) (15096369862500000000) := rfl
  have hInt10 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751979112137431145969 : Int) * 15096369862500000000 = (751979112137431145969 : Int) * 15096369862500000000 := rfl
  have hBridge13 : (q11EdgeS000G027082E0U / q11EdgeS000G027082Y) = q11EdgeS000G027082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082E0LogK : Int := 3
def q11EdgeS000G027082E0LogDown : Rat := ((397722264415 : Rat) / 549755813888)
def q11EdgeS000G027082E0LogUp : Rat := ((795444528831 : Rat) / 1099511627776)
def q11EdgeS000G027082E0LogY : Rat := ((-152033549473 : Rat) / 947478078303)
theorem q11EdgeS000G027082E0LogK_exact : logRed q11EdgeS000G027082E0LogArgument = q11EdgeS000G027082E0LogK := by
  have hBridge1 : q11EdgeS000G027082E0LogArgument = N3.frac (565700485474024644501615568938352584948961) (97743186211170453044118890673624025000000) := rfl
  have hInt2 : (97743186211170453044118890673624025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6435072644365144679105467016992293043359 : Int) * 565700485474024644501615568938352584948961 + (37243759489415418893817671644833174665935 : Int) * 97743186211170453044118890673624025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082E0LogArgument.num = (565700485474024644501615568938352584948961 : Int) ∧ q11EdgeS000G027082E0LogArgument.den = (97743186211170453044118890673624025000000 : Nat) := N3.canonical hInt2 (-6435072644365144679105467016992293043359) (37243759489415418893817671644833174665935) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 565700485474024644501615568938352584948961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (565700485474024644501615568938352584948961 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 565700485474024644501615568938352584948961 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97743186211170453044118890673624025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97743186211170453044118890673624025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97743186211170453044118890673624025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390972744844681812176475562694496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565700485474024644501615568938352584948961 : Int) * 1 * (390972744844681812176475562694496100000000 : Int) = (565700485474024644501615568938352584948961 : Int) * 97743186211170453044118890673624025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082E0LogArgument / pow2z (2 : Int)) = N3.frac (565700485474024644501615568938352584948961) (390972744844681812176475562694496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (390972744844681812176475562694496100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390972744844681812176475562694496099999999 rfl
  have hInt41 : (4 : Int) * 390972744844681812176475562694496100000000 < (565700485474024644501615568938352584948961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133210477043346684798944456037073354846882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G027082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G027082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 565700485474024644501615568938352584948961 : Int) - (Nat.log2 97743186211170453044118890673624025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G027082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G027082E0LogDown_exact : rdn (q11EdgeS000G027082E0LogArgument / pow2z q11EdgeS000G027082E0LogK) = q11EdgeS000G027082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G027082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G027082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E0LogArgument = N3.frac (565700485474024644501615568938352584948961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781945489689363624352951125388992200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (565700485474024644501615568938352584948961 : Int) * 1 * (781945489689363624352951125388992200000000 : Int) = (565700485474024644501615568938352584948961 : Int) * 97743186211170453044118890673624025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E0LogArgument / pow2z q11EdgeS000G027082E0LogK) = N3.frac (565700485474024644501615568938352584948961) (781945489689363624352951125388992200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781945489689363624352951125388992200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795444528830 : Int) * 781945489689363624352951125388992200000000 ≤ (565700485474024644501615568938352584948961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518808605936740910127243875504300989940736 rfl
  have hInt18 : (565700485474024644501615568938352584948961 : Int) * 1099511627776 < ((795444528830 : Int)+1) * 781945489689363624352951125388992200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263136883752622714225707249884691210059263 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082E0LogArgument / pow2z q11EdgeS000G027082E0LogK)) = N3.frac (795444528830) 1099511627776 := root129_rdn_cert (795444528830 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082E0LogDown = N3.frac (397722264415) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795444528830 : Int) * 549755813888 = (397722264415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082E0LogArgument / pow2z q11EdgeS000G027082E0LogK)) = q11EdgeS000G027082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082E0LogUp_exact : rup (q11EdgeS000G027082E0LogArgument / pow2z q11EdgeS000G027082E0LogK) = q11EdgeS000G027082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G027082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G027082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E0LogArgument = N3.frac (565700485474024644501615568938352584948961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781945489689363624352951125388992200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (565700485474024644501615568938352584948961 : Int) * 1 * (781945489689363624352951125388992200000000 : Int) = (565700485474024644501615568938352584948961 : Int) * 97743186211170453044118890673624025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E0LogArgument / pow2z q11EdgeS000G027082E0LogK) = N3.frac (565700485474024644501615568938352584948961) (781945489689363624352951125388992200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781945489689363624352951125388992200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795444528831 : Int)-1) * 781945489689363624352951125388992200000000 < (565700485474024644501615568938352584948961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518808605936740910127243875504300989940735 rfl
  have hInt18 : (565700485474024644501615568938352584948961 : Int) * 1099511627776 ≤ (795444528831 : Int) * 781945489689363624352951125388992200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263136883752622714225707249884691210059264 rfl
  have hBridge19 : (rup (q11EdgeS000G027082E0LogArgument / pow2z q11EdgeS000G027082E0LogK)) = N3.frac (795444528831) 1099511627776 := root129_rup_cert (795444528831 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082E0LogUp = N3.frac (795444528831) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795444528831 : Int) * 1099511627776 = (795444528831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082E0LogArgument / pow2z q11EdgeS000G027082E0LogK)) = q11EdgeS000G027082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082E0LogY_exact : logCoordinate q11EdgeS000G027082E0LogDown = q11EdgeS000G027082E0LogY := by
  have hBridge1 : q11EdgeS000G027082E0LogDown = N3.frac (397722264415) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397722264415 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-152033549473 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082E0LogDown - (1 : Rat)) = N3.frac (-152033549473) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397722264415 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947478078303 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082E0LogDown + (1 : Rat)) = N3.frac (947478078303) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-152033549473 : Int) * 549755813888 * (947478078303 : Int) = (-152033549473 : Int) * 549755813888 * (947478078303 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082E0LogDown - (1 : Rat)) / (q11EdgeS000G027082E0LogDown + (1 : Rat))) = N3.frac (-152033549473) (947478078303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082E0LogDown = ((q11EdgeS000G027082E0LogDown - (1 : Rat)) / (q11EdgeS000G027082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082E0LogDown = N3.frac (-152033549473) (947478078303) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt23 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-152033549473 : Int) * 947478078303 = (-152033549473 : Int) * 947478078303 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082E0LogDown = q11EdgeS000G027082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082E0LogH0 : Rat := ((75474599252357425642948728232828435043586376831180325383117337026151169548126709091647983244335592575532355231498944996356 : Rat) / 74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955)
def q11EdgeS000G027082E0LogH1 : Rat := ((28219775345478850287301315619483335466973415347440670475068218821586953888367033538815658938186969 : Rat) / 83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995)
def q11EdgeS000G027082E0LogH2 : Rat := ((18917316026129978465396125585719673379192606578615445608130830279267206176 : Rat) / 92844140043310950044824071031301402251164954639204725137698636713854056555)
def q11EdgeS000G027082E0LogH3 : Rat := ((3015358653768704164373794646186236388455758207037 : Rat) / 20684553595144292963874388835800795450198942589679)
def q11EdgeS000G027082E0LogH4 : Rat := ((373440355518534668153980 : Rat) / 3291620599170734597652633)
def q11EdgeS000G027082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082E0LogP1 : Rat := ((23114200165359138577729 : Rat) / 897714708864745799359809)
def q11EdgeS000G027082E0LogP2 : Rat := ((534266249284288429170332014768583208974797441 : Rat) / 805891698512115310280820344251979043514244516481)
def q11EdgeS000G027082E0LogP3 : Rat := ((12349137027552706362333045779506813040968196488347377306166608791489 : Rat) / 723460831506319091258369384659491446112973672513283572501547818549512129)
def q11EdgeS000G027082E0LogP4 : Rat := ((285440425124301426454690846190181991009639962001310196603460773853149501658171506980148481 : Rat) / 649461429730742158210276419148364757856898798859525808847350514626969710454207638096777480623361)
def q11EdgeS000G027082E0LogP5 : Rat := ((6597727121608310845174253254364717763336185984776149437229407607010208165917837443371567513402302486303579779649 : Rat) / 583031078309614758386903148249578374567789541177489399149516918063670354104960007738356053225494855956406734536049898049)
def q11EdgeS000G027082E0LogP6 : Rat := ((152501185325273291937596471805750753532425895438746620666724560008135341955617285140714217765876026175538718043578487586669425078837121 : Rat) / 523395574723814622282248523634129652317368151960880863954837286743697968337165460703193782916260016387704961962688479152663918830932623918112641)
theorem q11EdgeS000G027082E0LogH6_exact : hsum (q11EdgeS000G027082E0LogY ^ 2) 6 0 = q11EdgeS000G027082E0LogH6 := by
  have hBridge1 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt2 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge6 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge8 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082E0LogH5_exact : hsum (q11EdgeS000G027082E0LogY ^ 2) 5 1 = q11EdgeS000G027082E0LogH5 := by
  have hBridge1 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt2 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge6 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge8 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23114200165359138577729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 897714708864745799359809 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH6)) = q11EdgeS000G027082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082E0LogY ^ 2) 5 0 q11EdgeS000G027082E0LogH6 q11EdgeS000G027082E0LogH5 q11EdgeS000G027082E0LogH6_exact hBridge32
theorem q11EdgeS000G027082E0LogH4_exact : hsum (q11EdgeS000G027082E0LogY ^ 2) 4 2 = q11EdgeS000G027082E0LogH4 := by
  have hBridge1 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt2 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge6 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge8 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E0LogH4 = N3.frac (373440355518534668153980) (3291620599170734597652633) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9874861797512203792957899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23114200165359138577729 : Int) * (1 : Int) * (9874861797512203792957899 : Int) = (23114200165359138577729 : Int) * 897714708864745799359809 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH5) = N3.frac (23114200165359138577729) (9874861797512203792957899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9874861797512203792957899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3291620599170734597652633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9874861797512203792957899 + (23114200165359138577729 : Int) * 9) * (3291620599170734597652633 : Int) = (373440355518534668153980 : Int) * 9 * 9874861797512203792957899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH5)) = N3.frac (373440355518534668153980) (3291620599170734597652633) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3291620599170734597652633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3291620599170734597652633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (373440355518534668153980 : Int) * 3291620599170734597652633 = (373440355518534668153980 : Int) * 3291620599170734597652633 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH5)) = q11EdgeS000G027082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082E0LogY ^ 2) 4 1 q11EdgeS000G027082E0LogH5 q11EdgeS000G027082E0LogH4 q11EdgeS000G027082E0LogH5_exact hBridge32
theorem q11EdgeS000G027082E0LogH3_exact : hsum (q11EdgeS000G027082E0LogY ^ 2) 3 3 = q11EdgeS000G027082E0LogH3 := by
  have hBridge1 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt2 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge6 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge8 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E0LogH3 = N3.frac (3015358653768704164373794646186236388455758207037) (20684553595144292963874388835800795450198942589679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082E0LogH4 = N3.frac (373440355518534668153980) (3291620599170734597652633) := rfl
  have hInt19 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3291620599170734597652633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2954936227877756137696341262257256492885563227097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23114200165359138577729 : Int) * (373440355518534668153980 : Int) * (2954936227877756137696341262257256492885563227097 : Int) = (8631775127278289525350483418425699367170711420 : Int) * 897714708864745799359809 * 3291620599170734597652633 := rfl
  have hBridge23 : ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH4) = N3.frac (8631775127278289525350483418425699367170711420) (2954936227877756137696341262257256492885563227097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2954936227877756137696341262257256492885563227097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20684553595144292963874388835800795450198942589679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2954936227877756137696341262257256492885563227097 + (8631775127278289525350483418425699367170711420 : Int) * 7) * (20684553595144292963874388835800795450198942589679 : Int) = (3015358653768704164373794646186236388455758207037 : Int) * 7 * 2954936227877756137696341262257256492885563227097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH4)) = N3.frac (3015358653768704164373794646186236388455758207037) (20684553595144292963874388835800795450198942589679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20684553595144292963874388835800795450198942589679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20684553595144292963874388835800795450198942589679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3015358653768704164373794646186236388455758207037 : Int) * 20684553595144292963874388835800795450198942589679 = (3015358653768704164373794646186236388455758207037 : Int) * 20684553595144292963874388835800795450198942589679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH4)) = q11EdgeS000G027082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082E0LogY ^ 2) 3 2 q11EdgeS000G027082E0LogH4 q11EdgeS000G027082E0LogH3 q11EdgeS000G027082E0LogH4_exact hBridge32
theorem q11EdgeS000G027082E0LogH2_exact : hsum (q11EdgeS000G027082E0LogY ^ 2) 2 4 = q11EdgeS000G027082E0LogH2 := by
  have hBridge1 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt2 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge6 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge8 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E0LogH2 = N3.frac (18917316026129978465396125585719673379192606578615445608130830279267206176) (92844140043310950044824071031301402251164954639204725137698636713854056555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082E0LogH3 = N3.frac (3015358653768704164373794646186236388455758207037) (20684553595144292963874388835800795450198942589679) := rfl
  have hInt19 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20684553595144292963874388835800795450198942589679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18568828008662190008964814206260280450232990927840945027539727342770811311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23114200165359138577729 : Int) * (3015358653768704164373794646186236388455758207037 : Int) * (18568828008662190008964814206260280450232990927840945027539727342770811311 : Int) = (69697603493557691286262275891878585791923130154900116118220587299278973 : Int) * 897714708864745799359809 * 20684553595144292963874388835800795450198942589679 := rfl
  have hBridge23 : ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH3) = N3.frac (69697603493557691286262275891878585791923130154900116118220587299278973) (18568828008662190008964814206260280450232990927840945027539727342770811311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18568828008662190008964814206260280450232990927840945027539727342770811311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92844140043310950044824071031301402251164954639204725137698636713854056555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18568828008662190008964814206260280450232990927840945027539727342770811311 + (69697603493557691286262275891878585791923130154900116118220587299278973 : Int) * 5) * (92844140043310950044824071031301402251164954639204725137698636713854056555 : Int) = (18917316026129978465396125585719673379192606578615445608130830279267206176 : Int) * 5 * 18568828008662190008964814206260280450232990927840945027539727342770811311 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH3)) = N3.frac (18917316026129978465396125585719673379192606578615445608130830279267206176) (92844140043310950044824071031301402251164954639204725137698636713854056555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92844140043310950044824071031301402251164954639204725137698636713854056555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92844140043310950044824071031301402251164954639204725137698636713854056555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18917316026129978465396125585719673379192606578615445608130830279267206176 : Int) * 92844140043310950044824071031301402251164954639204725137698636713854056555 = (18917316026129978465396125585719673379192606578615445608130830279267206176 : Int) * 92844140043310950044824071031301402251164954639204725137698636713854056555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH3)) = q11EdgeS000G027082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082E0LogY ^ 2) 2 3 q11EdgeS000G027082E0LogH3 q11EdgeS000G027082E0LogH2 q11EdgeS000G027082E0LogH3_exact hBridge32
theorem q11EdgeS000G027082E0LogH1_exact : hsum (q11EdgeS000G027082E0LogY ^ 2) 1 5 = q11EdgeS000G027082E0LogH1 := by
  have hBridge1 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt2 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge6 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge8 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E0LogH1 = N3.frac (28219775345478850287301315619483335466973415347440670475068218821586953888367033538815658938186969) (83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082E0LogH2 = N3.frac (18917316026129978465396125585719673379192606578615445608130830279267206176) (92844140043310950044824071031301402251164954639204725137698636713854056555) := rfl
  have hInt19 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92844140043310950044824071031301402251164954639204725137698636713854056555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23114200165359138577729 : Int) * (18917316026129978465396125585719673379192606578615445608130830279267206176 : Int) * (83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 : Int) = (437258629219324630528379911469954158650522285116510874376002362544360718937040131342400044854304 : Int) * 897714708864745799359809 * 92844140043310950044824071031301402251164954639204725137698636713854056555 := rfl
  have hBridge23 : ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH2) = N3.frac (437258629219324630528379911469954158650522285116510874376002362544360718937040131342400044854304) (83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 + (437258629219324630528379911469954158650522285116510874376002362544360718937040131342400044854304 : Int) * 3) * (83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 : Int) = (28219775345478850287301315619483335466973415347440670475068218821586953888367033538815658938186969 : Int) * 3 * 83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH2)) = N3.frac (28219775345478850287301315619483335466973415347440670475068218821586953888367033538815658938186969) (83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28219775345478850287301315619483335466973415347440670475068218821586953888367033538815658938186969 : Int) * 83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 = (28219775345478850287301315619483335466973415347440670475068218821586953888367033538815658938186969 : Int) * 83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH2)) = q11EdgeS000G027082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082E0LogY ^ 2) 1 4 q11EdgeS000G027082E0LogH2 q11EdgeS000G027082E0LogH1 q11EdgeS000G027082E0LogH2_exact hBridge32
theorem q11EdgeS000G027082E0LogH0_exact : hsum (q11EdgeS000G027082E0LogY ^ 2) 0 6 = q11EdgeS000G027082E0LogH0 := by
  have hBridge1 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt2 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge6 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge8 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082E0LogH0 = N3.frac (75474599252357425642948728232828435043586376831180325383117337026151169548126709091647983244335592575532355231498944996356) (74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082E0LogH1 = N3.frac (28219775345478850287301315619483335466973415347440670475068218821586953888367033538815658938186969) (83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995) := rfl
  have hInt19 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23114200165359138577729 : Int) * (28219775345478850287301315619483335466973415347440670475068218821586953888367033538815658938186969 : Int) * (74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 : Int) = (652277535956864983296157540799210307386719046735852492262665874646807437990174765225623080397086061126824299372541413401 : Int) * 897714708864745799359809 * 83347550148778576970318807124040143924968679186972478802076649377127779508289980222419776679997995 := rfl
  have hBridge23 : ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH1) = N3.frac (652277535956864983296157540799210307386719046735852492262665874646807437990174765225623080397086061126824299372541413401) (74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 + (652277535956864983296157540799210307386719046735852492262665874646807437990174765225623080397086061126824299372541413401 : Int) * 1) * (74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 : Int) = (75474599252357425642948728232828435043586376831180325383117337026151169548126709091647983244335592575532355231498944996356 : Int) * 1 * 74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH1)) = N3.frac (75474599252357425642948728232828435043586376831180325383117337026151169548126709091647983244335592575532355231498944996356) (74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75474599252357425642948728232828435043586376831180325383117337026151169548126709091647983244335592575532355231498944996356 : Int) * 74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 = (75474599252357425642948728232828435043586376831180325383117337026151169548126709091647983244335592575532355231498944996356 : Int) * 74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082E0LogY ^ 2) * q11EdgeS000G027082E0LogH1)) = q11EdgeS000G027082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082E0LogY ^ 2) 0 5 q11EdgeS000G027082E0LogH1 q11EdgeS000G027082E0LogH0 q11EdgeS000G027082E0LogH1_exact hBridge32
theorem q11EdgeS000G027082E0LogP0_exact : (q11EdgeS000G027082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082E0LogP0 := by
  have hBridge1 : q11EdgeS000G027082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082E0LogP1_exact : (q11EdgeS000G027082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082E0LogP1 := by
  have hBridge1 : q11EdgeS000G027082E0LogP1 = N3.frac (23114200165359138577729) (897714708864745799359809) := rfl
  have hBridge2 : q11EdgeS000G027082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt4 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge8 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge10 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23114200165359138577729 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 1 * 897714708864745799359809 := rfl
  have hBridge15 : (q11EdgeS000G027082E0LogP0 * (q11EdgeS000G027082E0LogY ^ 2)) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23114200165359138577729 : Int) * 897714708864745799359809 = (23114200165359138577729 : Int) * 897714708864745799359809 := rfl
  have hBridge19 : (q11EdgeS000G027082E0LogP0 * (q11EdgeS000G027082E0LogY ^ 2)) = q11EdgeS000G027082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E0LogY ^ 2) 0 q11EdgeS000G027082E0LogP0 q11EdgeS000G027082E0LogP1 q11EdgeS000G027082E0LogP0_exact hBridge19
theorem q11EdgeS000G027082E0LogP2_exact : (q11EdgeS000G027082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082E0LogP2 := by
  have hBridge1 : q11EdgeS000G027082E0LogP2 = N3.frac (534266249284288429170332014768583208974797441) (805891698512115310280820344251979043514244516481) := rfl
  have hBridge2 : q11EdgeS000G027082E0LogP1 = N3.frac (23114200165359138577729) (897714708864745799359809) := rfl
  have hBridge3 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt4 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge8 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge10 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge9.trans hBridge8
  have hInt11 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (805891698512115310280820344251979043514244516481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23114200165359138577729 : Int) * (23114200165359138577729 : Int) * (805891698512115310280820344251979043514244516481 : Int) = (534266249284288429170332014768583208974797441 : Int) * 897714708864745799359809 * 897714708864745799359809 := rfl
  have hBridge15 : (q11EdgeS000G027082E0LogP1 * (q11EdgeS000G027082E0LogY ^ 2)) = N3.frac (534266249284288429170332014768583208974797441) (805891698512115310280820344251979043514244516481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (805891698512115310280820344251979043514244516481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (805891698512115310280820344251979043514244516481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (534266249284288429170332014768583208974797441 : Int) * 805891698512115310280820344251979043514244516481 = (534266249284288429170332014768583208974797441 : Int) * 805891698512115310280820344251979043514244516481 := rfl
  have hBridge19 : (q11EdgeS000G027082E0LogP1 * (q11EdgeS000G027082E0LogY ^ 2)) = q11EdgeS000G027082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E0LogY ^ 2) 1 q11EdgeS000G027082E0LogP1 q11EdgeS000G027082E0LogP2 q11EdgeS000G027082E0LogP1_exact hBridge19
theorem q11EdgeS000G027082E0LogP3_exact : (q11EdgeS000G027082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082E0LogP3 := by
  have hBridge1 : q11EdgeS000G027082E0LogP3 = N3.frac (12349137027552706362333045779506813040968196488347377306166608791489) (723460831506319091258369384659491446112973672513283572501547818549512129) := rfl
  have hBridge2 : q11EdgeS000G027082E0LogP2 = N3.frac (534266249284288429170332014768583208974797441) (805891698512115310280820344251979043514244516481) := rfl
  have hBridge3 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt4 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge8 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge10 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge9.trans hBridge8
  have hInt11 : (805891698512115310280820344251979043514244516481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (723460831506319091258369384659491446112973672513283572501547818549512129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (534266249284288429170332014768583208974797441 : Int) * (23114200165359138577729 : Int) * (723460831506319091258369384659491446112973672513283572501547818549512129 : Int) = (12349137027552706362333045779506813040968196488347377306166608791489 : Int) * 805891698512115310280820344251979043514244516481 * 897714708864745799359809 := rfl
  have hBridge15 : (q11EdgeS000G027082E0LogP2 * (q11EdgeS000G027082E0LogY ^ 2)) = N3.frac (12349137027552706362333045779506813040968196488347377306166608791489) (723460831506319091258369384659491446112973672513283572501547818549512129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (723460831506319091258369384659491446112973672513283572501547818549512129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (723460831506319091258369384659491446112973672513283572501547818549512129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12349137027552706362333045779506813040968196488347377306166608791489 : Int) * 723460831506319091258369384659491446112973672513283572501547818549512129 = (12349137027552706362333045779506813040968196488347377306166608791489 : Int) * 723460831506319091258369384659491446112973672513283572501547818549512129 := rfl
  have hBridge19 : (q11EdgeS000G027082E0LogP2 * (q11EdgeS000G027082E0LogY ^ 2)) = q11EdgeS000G027082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E0LogY ^ 2) 2 q11EdgeS000G027082E0LogP2 q11EdgeS000G027082E0LogP3 q11EdgeS000G027082E0LogP2_exact hBridge19
theorem q11EdgeS000G027082E0LogP4_exact : (q11EdgeS000G027082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082E0LogP4 := by
  have hBridge1 : q11EdgeS000G027082E0LogP4 = N3.frac (285440425124301426454690846190181991009639962001310196603460773853149501658171506980148481) (649461429730742158210276419148364757856898798859525808847350514626969710454207638096777480623361) := rfl
  have hBridge2 : q11EdgeS000G027082E0LogP3 = N3.frac (12349137027552706362333045779506813040968196488347377306166608791489) (723460831506319091258369384659491446112973672513283572501547818549512129) := rfl
  have hBridge3 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt4 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge8 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge10 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge9.trans hBridge8
  have hInt11 : (723460831506319091258369384659491446112973672513283572501547818549512129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (649461429730742158210276419148364757856898798859525808847350514626969710454207638096777480623361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12349137027552706362333045779506813040968196488347377306166608791489 : Int) * (23114200165359138577729 : Int) * (649461429730742158210276419148364757856898798859525808847350514626969710454207638096777480623361 : Int) = (285440425124301426454690846190181991009639962001310196603460773853149501658171506980148481 : Int) * 723460831506319091258369384659491446112973672513283572501547818549512129 * 897714708864745799359809 := rfl
  have hBridge15 : (q11EdgeS000G027082E0LogP3 * (q11EdgeS000G027082E0LogY ^ 2)) = N3.frac (285440425124301426454690846190181991009639962001310196603460773853149501658171506980148481) (649461429730742158210276419148364757856898798859525808847350514626969710454207638096777480623361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (649461429730742158210276419148364757856898798859525808847350514626969710454207638096777480623361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (649461429730742158210276419148364757856898798859525808847350514626969710454207638096777480623361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (285440425124301426454690846190181991009639962001310196603460773853149501658171506980148481 : Int) * 649461429730742158210276419148364757856898798859525808847350514626969710454207638096777480623361 = (285440425124301426454690846190181991009639962001310196603460773853149501658171506980148481 : Int) * 649461429730742158210276419148364757856898798859525808847350514626969710454207638096777480623361 := rfl
  have hBridge19 : (q11EdgeS000G027082E0LogP3 * (q11EdgeS000G027082E0LogY ^ 2)) = q11EdgeS000G027082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E0LogY ^ 2) 3 q11EdgeS000G027082E0LogP3 q11EdgeS000G027082E0LogP4 q11EdgeS000G027082E0LogP3_exact hBridge19
theorem q11EdgeS000G027082E0LogP5_exact : (q11EdgeS000G027082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082E0LogP5 := by
  have hBridge1 : q11EdgeS000G027082E0LogP5 = N3.frac (6597727121608310845174253254364717763336185984776149437229407607010208165917837443371567513402302486303579779649) (583031078309614758386903148249578374567789541177489399149516918063670354104960007738356053225494855956406734536049898049) := rfl
  have hBridge2 : q11EdgeS000G027082E0LogP4 = N3.frac (285440425124301426454690846190181991009639962001310196603460773853149501658171506980148481) (649461429730742158210276419148364757856898798859525808847350514626969710454207638096777480623361) := rfl
  have hBridge3 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt4 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge8 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge10 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge9.trans hBridge8
  have hInt11 : (649461429730742158210276419148364757856898798859525808847350514626969710454207638096777480623361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (583031078309614758386903148249578374567789541177489399149516918063670354104960007738356053225494855956406734536049898049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (285440425124301426454690846190181991009639962001310196603460773853149501658171506980148481 : Int) * (23114200165359138577729 : Int) * (583031078309614758386903148249578374567789541177489399149516918063670354104960007738356053225494855956406734536049898049 : Int) = (6597727121608310845174253254364717763336185984776149437229407607010208165917837443371567513402302486303579779649 : Int) * 649461429730742158210276419148364757856898798859525808847350514626969710454207638096777480623361 * 897714708864745799359809 := rfl
  have hBridge15 : (q11EdgeS000G027082E0LogP4 * (q11EdgeS000G027082E0LogY ^ 2)) = N3.frac (6597727121608310845174253254364717763336185984776149437229407607010208165917837443371567513402302486303579779649) (583031078309614758386903148249578374567789541177489399149516918063670354104960007738356053225494855956406734536049898049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (583031078309614758386903148249578374567789541177489399149516918063670354104960007738356053225494855956406734536049898049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (583031078309614758386903148249578374567789541177489399149516918063670354104960007738356053225494855956406734536049898049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6597727121608310845174253254364717763336185984776149437229407607010208165917837443371567513402302486303579779649 : Int) * 583031078309614758386903148249578374567789541177489399149516918063670354104960007738356053225494855956406734536049898049 = (6597727121608310845174253254364717763336185984776149437229407607010208165917837443371567513402302486303579779649 : Int) * 583031078309614758386903148249578374567789541177489399149516918063670354104960007738356053225494855956406734536049898049 := rfl
  have hBridge19 : (q11EdgeS000G027082E0LogP4 * (q11EdgeS000G027082E0LogY ^ 2)) = q11EdgeS000G027082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E0LogY ^ 2) 4 q11EdgeS000G027082E0LogP4 q11EdgeS000G027082E0LogP5 q11EdgeS000G027082E0LogP4_exact hBridge19
theorem q11EdgeS000G027082E0LogP6_exact : (q11EdgeS000G027082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082E0LogP6 := by
  have hBridge1 : q11EdgeS000G027082E0LogP6 = N3.frac (152501185325273291937596471805750753532425895438746620666724560008135341955617285140714217765876026175538718043578487586669425078837121) (523395574723814622282248523634129652317368151960880863954837286743697968337165460703193782916260016387704961962688479152663918830932623918112641) := rfl
  have hBridge2 : q11EdgeS000G027082E0LogP5 = N3.frac (6597727121608310845174253254364717763336185984776149437229407607010208165917837443371567513402302486303579779649) (583031078309614758386903148249578374567789541177489399149516918063670354104960007738356053225494855956406734536049898049) := rfl
  have hBridge3 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hInt4 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge8 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge10 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge9.trans hBridge8
  have hInt11 : (583031078309614758386903148249578374567789541177489399149516918063670354104960007738356053225494855956406734536049898049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (523395574723814622282248523634129652317368151960880863954837286743697968337165460703193782916260016387704961962688479152663918830932623918112641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6597727121608310845174253254364717763336185984776149437229407607010208165917837443371567513402302486303579779649 : Int) * (23114200165359138577729 : Int) * (523395574723814622282248523634129652317368151960880863954837286743697968337165460703193782916260016387704961962688479152663918830932623918112641 : Int) = (152501185325273291937596471805750753532425895438746620666724560008135341955617285140714217765876026175538718043578487586669425078837121 : Int) * 583031078309614758386903148249578374567789541177489399149516918063670354104960007738356053225494855956406734536049898049 * 897714708864745799359809 := rfl
  have hBridge15 : (q11EdgeS000G027082E0LogP5 * (q11EdgeS000G027082E0LogY ^ 2)) = N3.frac (152501185325273291937596471805750753532425895438746620666724560008135341955617285140714217765876026175538718043578487586669425078837121) (523395574723814622282248523634129652317368151960880863954837286743697968337165460703193782916260016387704961962688479152663918830932623918112641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523395574723814622282248523634129652317368151960880863954837286743697968337165460703193782916260016387704961962688479152663918830932623918112641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523395574723814622282248523634129652317368151960880863954837286743697968337165460703193782916260016387704961962688479152663918830932623918112641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152501185325273291937596471805750753532425895438746620666724560008135341955617285140714217765876026175538718043578487586669425078837121 : Int) * 523395574723814622282248523634129652317368151960880863954837286743697968337165460703193782916260016387704961962688479152663918830932623918112641 = (152501185325273291937596471805750753532425895438746620666724560008135341955617285140714217765876026175538718043578487586669425078837121 : Int) * 523395574723814622282248523634129652317368151960880863954837286743697968337165460703193782916260016387704961962688479152663918830932623918112641 := rfl
  have hBridge19 : (q11EdgeS000G027082E0LogP5 * (q11EdgeS000G027082E0LogY ^ 2)) = q11EdgeS000G027082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E0LogY ^ 2) 5 q11EdgeS000G027082E0LogP5 q11EdgeS000G027082E0LogP6 q11EdgeS000G027082E0LogP5_exact hBridge19
def q11EdgeS000G027082E0LogPositive : QI := ⟨((482608987953 : Rat) / 274877906944), ((965217976013 : Rat) / 549755813888)⟩
theorem q11EdgeS000G027082E0LogPositive_exact : logPos q11EdgeS000G027082E0LogArgument q11EdgeS000G027082E0LogK = q11EdgeS000G027082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082E0LogArgument q11EdgeS000G027082E0LogK q11EdgeS000G027082E0LogDown q11EdgeS000G027082E0LogUp q11EdgeS000G027082E0LogY q11EdgeS000G027082E0LogH0 q11EdgeS000G027082E0LogP6 q11EdgeS000G027082E0LogPositive
    q11EdgeS000G027082E0LogDown_exact q11EdgeS000G027082E0LogUp_exact q11EdgeS000G027082E0LogY_exact q11EdgeS000G027082E0LogH0_exact q11EdgeS000G027082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E0LogDown = N3.frac (397722264415) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G027082E0LogUp = N3.frac (795444528831) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G027082E0LogY = N3.frac (-152033549473) (947478078303) := rfl
  have hBridge7 : q11EdgeS000G027082E0LogH0 = N3.frac (75474599252357425642948728232828435043586376831180325383117337026151169548126709091647983244335592575532355231498944996356) (74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955) := rfl
  have hBridge8 : q11EdgeS000G027082E0LogP6 = N3.frac (152501185325273291937596471805750753532425895438746620666724560008135341955617285140714217765876026175538718043578487586669425078837121) (523395574723814622282248523634129652317368151960880863954837286743697968337165460703193782916260016387704961962688479152663918830932623918112641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397722264415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397722264414 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947478078303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947478078302 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-152033549473 : Int) * 1 < (0 : Int) * 947478078303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152033549472 rfl
  have hBridge16 : q11EdgeS000G027082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G027082E0LogY) = N3.frac (152033549473) (947478078303) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-152033549473) (947478078303))
  have hInt18 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-152033549473 : Int) * (75474599252357425642948728232828435043586376831180325383117337026151169548126709091647983244335592575532355231498944996356 : Int) * (70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365 : Int) = (-11474671219388131483366164307388153741920256333312074968118407337729368530271933081157742551678370360846969818400305222050795730720388 : Int) * 947478078303 * 74822321716400560659652570692029224736199657784444472890854671151504362110136534326422360163938506514405530932126403582955 := rfl
  have hBridge22 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogH0) = N3.frac (-11474671219388131483366164307388153741920256333312074968118407337729368530271933081157742551678370360846969818400305222050795730720388) (70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11474671219388131483366164307388153741920256333312074968118407337729368530271933081157742551678370360846969818400305222050795730720388 : Int) * (70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365 : Int) = (-22949342438776262966732328614776307483840512666624149936236814675458737060543866162315485103356740721693939636800610444101591461440776 : Int) * 1 * 70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogH0)) = N3.frac (-22949342438776262966732328614776307483840512666624149936236814675458737060543866162315485103356740721693939636800610444101591461440776) (70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (523395574723814622282248523634129652317368151960880863954837286743697968337165460703193782916260016387704961962688479152663918830932623918112641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (495905833331614118289596635242724040841609507290469882211055613024969527535942871081207708492114991498897985156945791415003687577137216863202779529372128223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152033549473 : Int) * (152501185325273291937596471805750753532425895438746620666724560008135341955617285140714217765876026175538718043578487586669425078837121 : Int) * (495905833331614118289596635242724040841609507290469882211055613024969527535942871081207708492114991498897985156945791415003687577137216863202779529372128223 : Int) = (23185296503841078627040145224989856833079101883893009394246032638861001793689113090694722793262808356743408672105387762466422413019850360862387233 : Int) * 947478078303 * 523395574723814622282248523634129652317368151960880863954837286743697968337165460703193782916260016387704961962688479152663918830932623918112641 := rfl
  have hBridge32 : ((-q11EdgeS000G027082E0LogY) * q11EdgeS000G027082E0LogP6) = N3.frac (23185296503841078627040145224989856833079101883893009394246032638861001793689113090694722793262808356743408672105387762466422413019850360862387233) (495905833331614118289596635242724040841609507290469882211055613024969527535942871081207708492114991498897985156945791415003687577137216863202779529372128223) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947478078303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-152033549473 : Int) * (-152033549473 : Int) * (897714708864745799359809 : Int) = (23114200165359138577729 : Int) * 947478078303 * 947478078303 := rfl
  have hBridge37 : (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) = N3.frac (23114200165359138577729) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G027082E0LogY ^ 2) = (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogY) := pow_two q11EdgeS000G027082E0LogY
  have hBridge39 : (q11EdgeS000G027082E0LogY ^ 2) = N3.frac (23114200165359138577729) (897714708864745799359809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 897714708864745799359809 - (23114200165359138577729 : Int) * 1) * (897714708864745799359809 : Int) = (874600508699386660782080 : Int) * 1 * 897714708864745799359809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G027082E0LogY ^ 2)) = N3.frac (874600508699386660782080) (897714708864745799359809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (495905833331614118289596635242724040841609507290469882211055613024969527535942871081207708492114991498897985156945791415003687577137216863202779529372128223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (897714708864745799359809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (483137337303191407893684294591159681503911380562103033381973997833747805681223988625395577451245459315386563287026007862639360493220157472077183692056821760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (874600508699386660782080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (23185296503841078627040145224989856833079101883893009394246032638861001793689113090694722793262808356743408672105387762466422413019850360862387233 : Int) * 897714708864745799359809 * (483137337303191407893684294591159681503911380562103033381973997833747805681223988625395577451245459315386563287026007862639360493220157472077183692056821760 : Int) = (23185296503841078627040145224989856833079101883893009394246032638861001793689113090694722793262808356743408672105387762466422413019850360862387233 : Int) * 495905833331614118289596635242724040841609507290469882211055613024969527535942871081207708492114991498897985156945791415003687577137216863202779529372128223 * (874600508699386660782080 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G027082E0LogY) * q11EdgeS000G027082E0LogP6) / ((1 : Rat) - (q11EdgeS000G027082E0LogY ^ 2))) = N3.frac (23185296503841078627040145224989856833079101883893009394246032638861001793689113090694722793262808356743408672105387762466422413019850360862387233) (483137337303191407893684294591159681503911380562103033381973997833747805681223988625395577451245459315386563287026007862639360493220157472077183692056821760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (483137337303191407893684294591159681503911380562103033381973997833747805681223988625395577451245459315386563287026007862639360493220157472077183692056821760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (241568668651595703946842147295579840751955690281051516690986998916873902840611994312697788725622729657693281643513003931319680246610078736038591846028410880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (23185296503841078627040145224989856833079101883893009394246032638861001793689113090694722793262808356743408672105387762466422413019850360862387233 : Int) * (241568668651595703946842147295579840751955690281051516690986998916873902840611994312697788725622729657693281643513003931319680246610078736038591846028410880 : Int) = (23185296503841078627040145224989856833079101883893009394246032638861001793689113090694722793262808356743408672105387762466422413019850360862387233 : Int) * 1 * 483137337303191407893684294591159681503911380562103033381973997833747805681223988625395577451245459315386563287026007862639360493220157472077183692056821760 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G027082E0LogY) * q11EdgeS000G027082E0LogP6) / ((1 : Rat) - (q11EdgeS000G027082E0LogY ^ 2)))) = N3.frac (23185296503841078627040145224989856833079101883893009394246032638861001793689113090694722793262808356743408672105387762466422413019850360862387233) (241568668651595703946842147295579840751955690281051516690986998916873902840611994312697788725622729657693281643513003931319680246610078736038591846028410880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G027082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G027082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G027082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G027082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795444528831 : Int) * 549755813888 - (397722264415 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G027082E0LogUp - q11EdgeS000G027082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795444528830 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397722264415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (795444528830 : Int) = (1 : Int) * 1099511627776 * (397722264415 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G027082E0LogUp - q11EdgeS000G027082E0LogDown) / q11EdgeS000G027082E0LogDown) = N3.frac (1) (795444528830) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (241568668651595703946842147295579840751955690281051516690986998916873902840611994312697788725622729657693281643513003931319680246610078736038591846028410880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (531451071033510548683052724050275649654302518618313336720171397617122586249346387487935135196370005246925219615728608648903296542542173219284902061262503936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22949342438776262966732328614776307483840512666624149936236814675458737060543866162315485103356740721693939636800610444101591461440776 : Int) * 241568668651595703946842147295579840751955690281051516690986998916873902840611994312697788725622729657693281643513003931319680246610078736038591846028410880 - (23185296503841078627040145224989856833079101883893009394246032638861001793689113090694722793262808356743408672105387762466422413019850360862387233 : Int) * 70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365) * (531451071033510548683052724050275649654302518618313336720171397617122586249346387487935135196370005246925219615728608648903296542542173219284902061262503936 : Int) = (-172041484947608873432272274276137310894954502780005945826228891258901504947467777121715150057138931128246119799108954714923388775096831627547360204855212719 : Int) * 70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365 * 241568668651595703946842147295579840751955690281051516690986998916873902840611994312697788725622729657693281643513003931319680246610078736038591846028410880 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082E0LogY) * q11EdgeS000G027082E0LogP6) / ((1 : Rat) - (q11EdgeS000G027082E0LogY ^ 2))))) = N3.frac (-172041484947608873432272274276137310894954502780005945826228891258901504947467777121715150057138931128246119799108954714923388775096831627547360204855212719) (531451071033510548683052724050275649654302518618313336720171397617122586249346387487935135196370005246925219615728608648903296542542173219284902061262503936) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G027082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (531451071033510548683052724050275649654302518618313336720171397617122586249346387487935135196370005246925219615728608648903296542542173219284902061262503936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (253415618435626291600729333901536774470473536786228817329488467033921521305726236099212234113869669555151567275871567081882141371985518083231402426368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-172041484947608873432272274276137310894954502780005945826228891258901504947467777121715150057138931128246119799108954714923388775096831627547360204855212719 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 531451071033510548683052724050275649654302518618313336720171397617122586249346387487935135196370005246925219615728608648903296542542173219284902061262503936) * (253415618435626291600729333901536774470473536786228817329488467033921521305726236099212234113869669555151567275871567081882141371985518083231402426368000000000000000000000 : Int) = (444927191510064266565811722087077675697354193921563887550766211902285795080010904328089721805352194255876316105405005566014720119395693143455717419289564723225795272975493 : Int) * 531451071033510548683052724050275649654302518618313336720171397617122586249346387487935135196370005246925219615728608648903296542542173219284902061262503936 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082E0LogY) * q11EdgeS000G027082E0LogP6) / ((1 : Rat) - (q11EdgeS000G027082E0LogY ^ 2))))) + ((q11EdgeS000G027082E0LogK : Rat) * L2.lo)) = N3.frac (444927191510064266565811722087077675697354193921563887550766211902285795080010904328089721805352194255876316105405005566014720119395693143455717419289564723225795272975493) (253415618435626291600729333901536774470473536786228817329488467033921521305726236099212234113869669555151567275871567081882141371985518083231402426368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (241568668651595703946842147295579840751955690281051516690986998916873902840611994312697788725622729657693281643513003931319680246610078736038591846028410880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2657255355167552743415263620251378248271512593091566683600856988085612931246731937439675675981850026234626098078643043244516482712710866096424510306312519680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22949342438776262966732328614776307483840512666624149936236814675458737060543866162315485103356740721693939636800610444101591461440776 : Int) * 241568668651595703946842147295579840751955690281051516690986998916873902840611994312697788725622729657693281643513003931319680246610078736038591846028410880 + (23185296503841078627040145224989856833079101883893009394246032638861001793689113090694722793262808356743408672105387762466422413019850360862387233 : Int) * 70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365) * (2657255355167552743415263620251378248271512593091566683600856988085612931246731937439675675981850026234626098078643043244516482712710866096424510306312519680 : Int) = (-860207424227967844076857641585803359524995663572289487685498249621094806682396846147415262290410754189448815147189782788298413101222865051300093085303544469 : Int) * 70892509594024027771999399706917708692569363876931683781036762885878365179634009580551052325258196192132799234005549192264817246125365 * 241568668651595703946842147295579840751955690281051516690986998916873902840611994312697788725622729657693281643513003931319680246610078736038591846028410880 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082E0LogY) * q11EdgeS000G027082E0LogP6) / ((1 : Rat) - (q11EdgeS000G027082E0LogY ^ 2))))) = N3.frac (-860207424227967844076857641585803359524995663572289487685498249621094806682396846147415262290410754189448815147189782788298413101222865051300093085303544469) (2657255355167552743415263620251378248271512593091566683600856988085612931246731937439675675981850026234626098078643043244516482712710866096424510306312519680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2657255355167552743415263620251378248271512593091566683600856988085612931246731937439675675981850026234626098078643043244516482712710866096424510306312519680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795444528830 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2657255355167552743415263620251378248271512593091566683600856988085612931246731937439675675981850026234626098078643043244516482712710866096424510306312519680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-860207424227967844076857641585803359524995663572289487685498249621094806682396846147415262290410754189448815147189782788298413101222865051300093085303544469 : Int) * 795444528830 + (1 : Int) * 2657255355167552743415263620251378248271512593091566683600856988085612931246731937439675675981850026234626098078643043244516482712710866096424510306312519680) * (2657255355167552743415263620251378248271512593091566683600856988085612931246731937439675675981850026234626098078643043244516482712710866096424510306312519680 : Int) = (-860207424224627252421678310627332778500745037263193182284121934916647539702901851949320927353931842766596769900274175691258091073008410857085416326727309973 : Int) * 2657255355167552743415263620251378248271512593091566683600856988085612931246731937439675675981850026234626098078643043244516482712710866096424510306312519680 * 795444528830 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082E0LogY) * q11EdgeS000G027082E0LogP6) / ((1 : Rat) - (q11EdgeS000G027082E0LogY ^ 2))))) + ((q11EdgeS000G027082E0LogUp - q11EdgeS000G027082E0LogDown) / q11EdgeS000G027082E0LogDown)) = N3.frac (-860207424224627252421678310627332778500745037263193182284121934916647539702901851949320927353931842766596769900274175691258091073008410857085416326727309973) (2657255355167552743415263620251378248271512593091566683600856988085612931246731937439675675981850026234626098078643043244516482712710866096424510306312519680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G027082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2657255355167552743415263620251378248271512593091566683600856988085612931246731937439675675981850026234626098078643043244516482712710866096424510306312519680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (253415618435626291600729333901536774470473536786228817329488467033921521305726236099212234113869669555151567275871567081882141371985518083231402426368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-860207424224627252421678310627332778500745037263193182284121934916647539702901851949320927353931842766596769900274175691258091073008410857085416326727309973 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2657255355167552743415263620251378248271512593091566683600856988085612931246731937439675675981850026234626098078643043244516482712710866096424510306312519680) * (253415618435626291600729333901536774470473536786228817329488467033921521305726236099212234113869669555151567275871567081882141371985518083231402426368000000000000000000000 : Int) = (444927191559027538159635615330758289616066167826897471534362733199467371340123629073221372894591601670022058152067922508807873033129335379248348010270751229524744851348347 : Int) * 2657255355167552743415263620251378248271512593091566683600856988085612931246731937439675675981850026234626098078643043244516482712710866096424510306312519680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082E0LogY) * q11EdgeS000G027082E0LogP6) / ((1 : Rat) - (q11EdgeS000G027082E0LogY ^ 2))))) + ((q11EdgeS000G027082E0LogUp - q11EdgeS000G027082E0LogDown) / q11EdgeS000G027082E0LogDown)) + ((q11EdgeS000G027082E0LogK : Rat) * L2.hi)) = N3.frac (444927191559027538159635615330758289616066167826897471534362733199467371340123629073221372894591601670022058152067922508807873033129335379248348010270751229524744851348347) (253415618435626291600729333901536774470473536786228817329488467033921521305726236099212234113869669555151567275871567081882141371985518083231402426368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (253415618435626291600729333901536774470473536786228817329488467033921521305726236099212234113869669555151567275871567081882141371985518083231402426368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930435951812 : Int) * 253415618435626291600729333901536774470473536786228817329488467033921521305726236099212234113869669555151567275871567081882141371985518083231402426368000000000000000000000 ≤ (444927191510064266565811722087077675697354193921563887550766211902285795080010904328089721805352194255876316105405005566014720119395693143455717419289564723225795272975493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229994541561427219102604506519581418837452313047430610998523530854497947524730357774820597034990972259501880046026223820208484322047961863630884145685074181410571386093568 rfl
  have hInt115 : (444927191510064266565811722087077675697354193921563887550766211902285795080010904328089721805352194255876316105405005566014720119395693143455717419289564723225795272975493 : Int) * 1099511627776 < ((1930435951812 : Int)+1) * 253415618435626291600729333901536774470473536786228817329488467033921521305726236099212234113869669555151567275871567081882141371985518083231402426368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23421076874199072498124827381955355633021223738798206330964936179423573780995878324391637078878697295649687229845343261673657049937556219600518280682925818589428613906431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082E0LogY) * q11EdgeS000G027082E0LogP6) / ((1 : Rat) - (q11EdgeS000G027082E0LogY ^ 2))))) + ((q11EdgeS000G027082E0LogK : Rat) * L2.lo))) = N3.frac (1930435951812) 1099511627776 := root129_rdn_cert (1930435951812 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (253415618435626291600729333901536774470473536786228817329488467033921521305726236099212234113869669555151567275871567081882141371985518083231402426368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930435952026 : Int)-1) * 253415618435626291600729333901536774470473536786228817329488467033921521305726236099212234113869669555151567275871567081882141371985518083231402426368000000000000000000000 < (444927191559027538159635615330758289616066167826897471534362733199467371340123629073221372894591601670022058152067922508807873033129335379248348010270751229524744851348347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88154266136717876788176820710253030581953631664906134092646007423234275175378489190719014473779163237967606832171467625866652458711880810119407861905602377096158376886271 rfl
  have hInt119 : (444927191559027538159635615330758289616066167826897471534362733199467371340123629073221372894591601670022058152067922508807873033129335379248348010270751229524744851348347 : Int) * 1099511627776 ≤ (1930435952026 : Int) * 253415618435626291600729333901536774470473536786228817329488467033921521305726236099212234113869669555151567275871567081882141371985518083231402426368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165261352298908414812552513191283743888519905121322683236842459610687246130347746908493219640090506317183960443700099456015488913273637273111994564462397622903841623113728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082E0LogY) * q11EdgeS000G027082E0LogP6) / ((1 : Rat) - (q11EdgeS000G027082E0LogY ^ 2))))) + ((q11EdgeS000G027082E0LogUp - q11EdgeS000G027082E0LogDown) / q11EdgeS000G027082E0LogDown)) + ((q11EdgeS000G027082E0LogK : Rat) * L2.hi))) = N3.frac (1930435952026) 1099511627776 := root129_rup_cert (1930435952026 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G027082E0LogPositive.lo = N3.frac (482608987953) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G027082E0LogPositive.hi = N3.frac (965217976013) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930435951812 : Int) * 274877906944 = (482608987953 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082E0LogY) * q11EdgeS000G027082E0LogP6) / ((1 : Rat) - (q11EdgeS000G027082E0LogY ^ 2))))) + ((q11EdgeS000G027082E0LogK : Rat) * L2.lo))) = q11EdgeS000G027082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930435952026 : Int) * 549755813888 = (965217976013 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G027082E0LogY * q11EdgeS000G027082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082E0LogY) * q11EdgeS000G027082E0LogP6) / ((1 : Rat) - (q11EdgeS000G027082E0LogY ^ 2))))) + ((q11EdgeS000G027082E0LogUp - q11EdgeS000G027082E0LogDown) / q11EdgeS000G027082E0LogDown)) + ((q11EdgeS000G027082E0LogK : Rat) * L2.hi))) = q11EdgeS000G027082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G027082E0LogValue : QI := ⟨((482608987953 : Rat) / 274877906944), ((965217976013 : Rat) / 549755813888)⟩
theorem q11EdgeS000G027082E0LogValue_exact : logI q11EdgeS000G027082E0LogArgument = q11EdgeS000G027082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082E0LogArgument q11EdgeS000G027082E0LogK q11EdgeS000G027082E0LogPositive q11EdgeS000G027082E0LogValue q11EdgeS000G027082E0LogK_exact q11EdgeS000G027082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E0LogArgument = N3.frac (565700485474024644501615568938352584948961) (97743186211170453044118890673624025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt7 : (0 : Int) * 97743186211170453044118890673624025000000 < (565700485474024644501615568938352584948961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565700485474024644501615568938352584948960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082E0LogPositive.lo = N3.frac (482608987953) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G027082E0LogPositive.hi = N3.frac (965217976013) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G027082E0LogValue.lo = N3.frac (482608987953) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G027082E0LogValue.hi = N3.frac (965217976013) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (482608987953 : Int) * 274877906944 = (482608987953 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G027082E0LogPositive.lo = q11EdgeS000G027082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (965217976013 : Int) * 549755813888 = (965217976013 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G027082E0LogPositive.hi = q11EdgeS000G027082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082E0AtanMagnitude : Rat := ((751979112137431145969 : Rat) / 15096369862500000000)
def q11EdgeS000G027082E0AtanReduced : Rat := ((15096369862500000000 : Rat) / 751979112137431145969)
def q11EdgeS000G027082E0AtanRatio : Rat := ((15096369862500000000 : Rat) / 751979112137431145969)
def q11EdgeS000G027082E0AtanDown : Rat := ((22073264979 : Rat) / 1099511627776)
def q11EdgeS000G027082E0AtanUp : Rat := ((5518316245 : Rat) / 274877906944)
def q11EdgeS000G027082E0AtanIndex : Nat := 0
theorem q11EdgeS000G027082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082E0AtanArgument = q11EdgeS000G027082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082E0AtanArgument = N3.frac (751979112137431145969) (15096369862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (0 : Int) * 15096369862500000000 ≤ (751979112137431145969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751979112137431145969 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082E0AtanMagnitude = N3.frac (751979112137431145969) (15096369862500000000) := rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751979112137431145969 : Int) * 15096369862500000000 = (751979112137431145969 : Int) * 15096369862500000000 := rfl
  have hBridge11 : q11EdgeS000G027082E0AtanArgument = q11EdgeS000G027082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082E0AtanMagnitude = q11EdgeS000G027082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G027082E0AtanMagnitude = N3.frac (751979112137431145969) (15096369862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (1 : Int) * 15096369862500000000 < (751979112137431145969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736882742274931145968 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751979112137431145969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751979112137431145969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15096369862500000000 * (751979112137431145969 : Int) = (15096369862500000000 : Int) * 1 * (751979112137431145969 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082E0AtanMagnitude) = N3.frac (15096369862500000000) (751979112137431145969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082E0AtanReduced = N3.frac (15096369862500000000) (751979112137431145969) := rfl
  have hInt14 : (751979112137431145969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751979112137431145969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15096369862500000000 : Int) * 751979112137431145969 = (15096369862500000000 : Int) * 751979112137431145969 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082E0AtanMagnitude) = q11EdgeS000G027082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082E0AtanIndex_exact : atIdx q11EdgeS000G027082E0AtanReduced = q11EdgeS000G027082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G027082E0AtanReduced = N3.frac (15096369862500000000) (751979112137431145969) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751979112137431145969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751979112137431145968 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15096369862500000000 : Int) * 8 < (1 : Int) * 751979112137431145969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 631208153237431145968 rfl
  have hBridge13 : q11EdgeS000G027082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082E0AtanIndex]
theorem q11EdgeS000G027082E0AtanRatio_exact : (q11EdgeS000G027082E0AtanReduced - (q11EdgeS000G027082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082E0AtanReduced * ((q11EdgeS000G027082E0AtanIndex : Rat) / 4)) = q11EdgeS000G027082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G027082E0AtanReduced = N3.frac (15096369862500000000) (751979112137431145969) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751979112137431145969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751979112137431145969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15096369862500000000 : Int) * 1 - (0 : Int) * 751979112137431145969) * (751979112137431145969 : Int) = (15096369862500000000 : Int) * 751979112137431145969 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082E0AtanReduced - ((q11EdgeS000G027082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (15096369862500000000) (751979112137431145969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751979112137431145969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15096369862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751979112137431145969 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082E0AtanReduced * ((q11EdgeS000G027082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082E0AtanReduced * ((q11EdgeS000G027082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751979112137431145969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751979112137431145969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15096369862500000000 : Int) * 1 * (751979112137431145969 : Int) = (15096369862500000000 : Int) * 751979112137431145969 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082E0AtanReduced - ((q11EdgeS000G027082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082E0AtanReduced * ((q11EdgeS000G027082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15096369862500000000) (751979112137431145969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082E0AtanRatio = N3.frac (15096369862500000000) (751979112137431145969) := rfl
  have hInt35 : (751979112137431145969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751979112137431145969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15096369862500000000 : Int) * 751979112137431145969 = (15096369862500000000 : Int) * 751979112137431145969 := rfl
  have hBridge38 : ((q11EdgeS000G027082E0AtanReduced - ((q11EdgeS000G027082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082E0AtanReduced * ((q11EdgeS000G027082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082E0AtanDown_exact : rdn q11EdgeS000G027082E0AtanRatio = q11EdgeS000G027082E0AtanDown := by
  have hBridge1 : q11EdgeS000G027082E0AtanRatio = N3.frac (15096369862500000000) (751979112137431145969) := rfl
  have hInt2 : 0 < (751979112137431145969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22073264979 : Int) * 751979112137431145969 ≤ (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143251551458635280349 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 < ((22073264979 : Int)+1) * 751979112137431145969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608727560678795865619 rfl
  have hBridge5 : (rdn q11EdgeS000G027082E0AtanRatio) = N3.frac (22073264979) 1099511627776 := root129_rdn_cert (22073264979 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22073264979 : Int) * 1099511627776 = (22073264979 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082E0AtanRatio) = q11EdgeS000G027082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082E0AtanUp_exact : rup q11EdgeS000G027082E0AtanRatio = q11EdgeS000G027082E0AtanUp := by
  have hBridge1 : q11EdgeS000G027082E0AtanRatio = N3.frac (15096369862500000000) (751979112137431145969) := rfl
  have hInt2 : 0 < (751979112137431145969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22073264980 : Int)-1) * 751979112137431145969 < (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143251551458635280348 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 ≤ (22073264980 : Int) * 751979112137431145969 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 608727560678795865620 rfl
  have hBridge5 : (rup q11EdgeS000G027082E0AtanRatio) = N3.frac (22073264980) 1099511627776 := root129_rup_cert (22073264980 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082E0AtanUp = N3.frac (5518316245) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22073264980 : Int) * 274877906944 = (5518316245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082E0AtanRatio) = q11EdgeS000G027082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082E0AtanH0 : Rat := ((994032676940483739783370619041383469903375775086163260902427705044849245670019979338830312833908822475384788918892014849477 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G027082E0AtanH1 : Rat := ((822156207588552018968869274207897187559672666840173376984966294594317272424208354140444196371287689 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G027082E0AtanH2 : Rat := ((136008071529533113749829237596496304509176032480257455646161618182058191477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G027082E0AtanH3 : Rat := ((16071480246962967420463572869188940986998022952055 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G027082E0AtanH4 : Rat := ((13293798954519422590933967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G027082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082E0AtanP1 : Rat := ((487229026833147870441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G027082E0AtanP2 : Rat := ((237392124588776327552020614952373321534481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G027082E0AtanP3 : Rat := ((115664333841242883665631518705204539833731078520780611502176121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G027082E0AtanP4 : Rat := ((56355020816773102263645352436304392784616815359407862390956191153287931248471939361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G027082E0AtanP5 : Rat := ((27457801949718148661067054881412558251944194675343238430377576810063420676834310718161907099962436328201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G027082E0AtanP6 : Rat := ((13378238122938483768053318587696258522415579279583039617853586030404977017464486849647819342855876730957371500160718502606641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G027082E0AtanH6_exact : hsum (-q11EdgeS000G027082E0AtanDown ^ 2) 6 0 = q11EdgeS000G027082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge8 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (-487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082E0AtanH5_exact : hsum (-q11EdgeS000G027082E0AtanDown ^ 2) 5 1 = q11EdgeS000G027082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge8 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (-487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-487229026833147870441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH6)) = q11EdgeS000G027082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082E0AtanDown ^ 2) 5 0 q11EdgeS000G027082E0AtanH6 q11EdgeS000G027082E0AtanH5 q11EdgeS000G027082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d6af125f246d8a77 : q11EdgeS000G027082E0AtanH4 = N3.frac (13293798954519422590933967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanH4_exact : hsum (-q11EdgeS000G027082E0AtanDown ^ 2) 4 2 = q11EdgeS000G027082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge8 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (-487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E0AtanH4 = N3.frac (13293798954519422590933967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6af125f246d8a77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-487229026833147870441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-487229026833147870441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH5) = N3.frac (-487229026833147870441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-487229026833147870441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293798954519422590933967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH5)) = N3.frac (13293798954519422590933967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293798954519422590933967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293798954519422590933967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH5)) = q11EdgeS000G027082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082E0AtanDown ^ 2) 4 1 q11EdgeS000G027082E0AtanH5 q11EdgeS000G027082E0AtanH4 q11EdgeS000G027082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8f57a37088cca261 : q11EdgeS000G027082E0AtanH3 = N3.frac (16071480246962967420463572869188940986998022952055) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanH3_exact : hsum (-q11EdgeS000G027082E0AtanDown ^ 2) 3 3 = q11EdgeS000G027082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge8 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (-487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E0AtanH3 = N3.frac (16071480246962967420463572869188940986998022952055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f57a37088cca261
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082E0AtanH4 = N3.frac (13293798954519422590933967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6af125f246d8a77
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-487229026833147870441 : Int) * (13293798954519422590933967 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-719680525280668539565755812881747031033574383 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH4) = N3.frac (-719680525280668539565755812881747031033574383) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-719680525280668539565755812881747031033574383 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16071480246962967420463572869188940986998022952055 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH4)) = N3.frac (16071480246962967420463572869188940986998022952055) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16071480246962967420463572869188940986998022952055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16071480246962967420463572869188940986998022952055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH4)) = q11EdgeS000G027082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082E0AtanDown ^ 2) 3 2 q11EdgeS000G027082E0AtanH4 q11EdgeS000G027082E0AtanH3 q11EdgeS000G027082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_073481563c02051a : q11EdgeS000G027082E0AtanH2 = N3.frac (136008071529533113749829237596496304509176032480257455646161618182058191477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanH2_exact : hsum (-q11EdgeS000G027082E0AtanDown ^ 2) 2 4 = q11EdgeS000G027082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge8 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (-487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E0AtanH2 = N3.frac (136008071529533113749829237596496304509176032480257455646161618182058191477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_073481563c02051a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082E0AtanH3 = N3.frac (16071480246962967420463572869188940986998022952055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f57a37088cca261
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-487229026833147870441 : Int) * (16071480246962967420463572869188940986998022952055 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-7830491680495925616933992141684241908045515833040825840411863494706255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH3) = N3.frac (-7830491680495925616933992141684241908045515833040825840411863494706255) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-7830491680495925616933992141684241908045515833040825840411863494706255 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136008071529533113749829237596496304509176032480257455646161618182058191477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH3)) = N3.frac (136008071529533113749829237596496304509176032480257455646161618182058191477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136008071529533113749829237596496304509176032480257455646161618182058191477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136008071529533113749829237596496304509176032480257455646161618182058191477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH3)) = q11EdgeS000G027082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082E0AtanDown ^ 2) 2 3 q11EdgeS000G027082E0AtanH3 q11EdgeS000G027082E0AtanH2 q11EdgeS000G027082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9f0819ec8e195d9b : q11EdgeS000G027082E0AtanH1 = N3.frac (822156207588552018968869274207897187559672666840173376984966294594317272424208354140444196371287689) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanH1_exact : hsum (-q11EdgeS000G027082E0AtanDown ^ 2) 1 5 = q11EdgeS000G027082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge8 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (-487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E0AtanH1 = N3.frac (822156207588552018968869274207897187559672666840173376984966294594317272424208354140444196371287689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9f0819ec8e195d9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082E0AtanH2 = N3.frac (136008071529533113749829237596496304509176032480257455646161618182058191477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_073481563c02051a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-487229026833147870441 : Int) * (136008071529533113749829237596496304509176032480257455646161618182058191477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-66267080332787584404694222460125520789524755712646481548241472412440667112752539465402366431357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH2) = N3.frac (-66267080332787584404694222460125520789524755712646481548241472412440667112752539465402366431357) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-66267080332787584404694222460125520789524755712646481548241472412440667112752539465402366431357 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822156207588552018968869274207897187559672666840173376984966294594317272424208354140444196371287689 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH2)) = N3.frac (822156207588552018968869274207897187559672666840173376984966294594317272424208354140444196371287689) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822156207588552018968869274207897187559672666840173376984966294594317272424208354140444196371287689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822156207588552018968869274207897187559672666840173376984966294594317272424208354140444196371287689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH2)) = q11EdgeS000G027082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082E0AtanDown ^ 2) 1 4 q11EdgeS000G027082E0AtanH2 q11EdgeS000G027082E0AtanH1 q11EdgeS000G027082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4e49cb989ad3d2e4 : q11EdgeS000G027082E0AtanH0 = N3.frac (994032676940483739783370619041383469903375775086163260902427705044849245670019979338830312833908822475384788918892014849477) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanH0_exact : hsum (-q11EdgeS000G027082E0AtanDown ^ 2) 0 6 = q11EdgeS000G027082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge8 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (-487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082E0AtanH0 = N3.frac (994032676940483739783370619041383469903375775086163260902427705044849245670019979338830312833908822475384788918892014849477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e49cb989ad3d2e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082E0AtanH1 = N3.frac (822156207588552018968869274207897187559672666840173376984966294594317272424208354140444196371287689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9f0819ec8e195d9b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-487229026833147870441 : Int) * (822156207588552018968869274207897187559672666840173376984966294594317272424208354140444196371287689 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-133526122976067234158262179776101713560955153087791537376147223300088806463880593583148178944242627437932290615770100283 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH1) = N3.frac (-133526122976067234158262179776101713560955153087791537376147223300088806463880593583148178944242627437932290615770100283) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-133526122976067234158262179776101713560955153087791537376147223300088806463880593583148178944242627437932290615770100283 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994032676940483739783370619041383469903375775086163260902427705044849245670019979338830312833908822475384788918892014849477 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH1)) = N3.frac (994032676940483739783370619041383469903375775086163260902427705044849245670019979338830312833908822475384788918892014849477) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994032676940483739783370619041383469903375775086163260902427705044849245670019979338830312833908822475384788918892014849477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994032676940483739783370619041383469903375775086163260902427705044849245670019979338830312833908822475384788918892014849477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082E0AtanDown ^ 2)) * q11EdgeS000G027082E0AtanH1)) = q11EdgeS000G027082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082E0AtanDown ^ 2) 0 5 q11EdgeS000G027082E0AtanH1 q11EdgeS000G027082E0AtanH0 q11EdgeS000G027082E0AtanH1_exact hBridge33
theorem q11EdgeS000G027082E0AtanP0_exact : (q11EdgeS000G027082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G027082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_004dbec97eb26bf5 : q11EdgeS000G027082E0AtanP1 = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanP1_exact : (q11EdgeS000G027082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G027082E0AtanP1 = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_004dbec97eb26bf5
  have hBridge2 : q11EdgeS000G027082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge10 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (487229026833147870441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E0AtanP0 * (q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (487229026833147870441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (487229026833147870441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082E0AtanP0 * (q11EdgeS000G027082E0AtanDown ^ 2)) = q11EdgeS000G027082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E0AtanDown ^ 2) 0 q11EdgeS000G027082E0AtanP0 q11EdgeS000G027082E0AtanP1 q11EdgeS000G027082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cd54a7fa5eed6f1c : q11EdgeS000G027082E0AtanP2 = N3.frac (237392124588776327552020614952373321534481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanP2_exact : (q11EdgeS000G027082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G027082E0AtanP2 = N3.frac (237392124588776327552020614952373321534481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd54a7fa5eed6f1c
  have hBridge2 : q11EdgeS000G027082E0AtanP1 = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_004dbec97eb26bf5
  have hBridge3 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge10 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (487229026833147870441 : Int) * (487229026833147870441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (237392124588776327552020614952373321534481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E0AtanP1 * (q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (237392124588776327552020614952373321534481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237392124588776327552020614952373321534481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (237392124588776327552020614952373321534481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082E0AtanP1 * (q11EdgeS000G027082E0AtanDown ^ 2)) = q11EdgeS000G027082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E0AtanDown ^ 2) 1 q11EdgeS000G027082E0AtanP1 q11EdgeS000G027082E0AtanP2 q11EdgeS000G027082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_001165b7a3bf090f : q11EdgeS000G027082E0AtanP3 = N3.frac (115664333841242883665631518705204539833731078520780611502176121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanP3_exact : (q11EdgeS000G027082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G027082E0AtanP3 = N3.frac (115664333841242883665631518705204539833731078520780611502176121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_001165b7a3bf090f
  have hBridge2 : q11EdgeS000G027082E0AtanP2 = N3.frac (237392124588776327552020614952373321534481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd54a7fa5eed6f1c
  have hBridge3 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge10 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (237392124588776327552020614952373321534481 : Int) * (487229026833147870441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (115664333841242883665631518705204539833731078520780611502176121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E0AtanP2 * (q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (115664333841242883665631518705204539833731078520780611502176121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115664333841242883665631518705204539833731078520780611502176121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (115664333841242883665631518705204539833731078520780611502176121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082E0AtanP2 * (q11EdgeS000G027082E0AtanDown ^ 2)) = q11EdgeS000G027082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E0AtanDown ^ 2) 2 q11EdgeS000G027082E0AtanP2 q11EdgeS000G027082E0AtanP3 q11EdgeS000G027082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_abbb9a456eeb1475 : q11EdgeS000G027082E0AtanP4 = N3.frac (56355020816773102263645352436304392784616815359407862390956191153287931248471939361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanP4_exact : (q11EdgeS000G027082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G027082E0AtanP4 = N3.frac (56355020816773102263645352436304392784616815359407862390956191153287931248471939361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_abbb9a456eeb1475
  have hBridge2 : q11EdgeS000G027082E0AtanP3 = N3.frac (115664333841242883665631518705204539833731078520780611502176121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_001165b7a3bf090f
  have hBridge3 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge10 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115664333841242883665631518705204539833731078520780611502176121 : Int) * (487229026833147870441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (56355020816773102263645352436304392784616815359407862390956191153287931248471939361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E0AtanP3 * (q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (56355020816773102263645352436304392784616815359407862390956191153287931248471939361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56355020816773102263645352436304392784616815359407862390956191153287931248471939361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (56355020816773102263645352436304392784616815359407862390956191153287931248471939361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082E0AtanP3 * (q11EdgeS000G027082E0AtanDown ^ 2)) = q11EdgeS000G027082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E0AtanDown ^ 2) 3 q11EdgeS000G027082E0AtanP3 q11EdgeS000G027082E0AtanP4 q11EdgeS000G027082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_84e77780f392f801 : q11EdgeS000G027082E0AtanP5 = N3.frac (27457801949718148661067054881412558251944194675343238430377576810063420676834310718161907099962436328201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanP5_exact : (q11EdgeS000G027082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G027082E0AtanP5 = N3.frac (27457801949718148661067054881412558251944194675343238430377576810063420676834310718161907099962436328201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84e77780f392f801
  have hBridge2 : q11EdgeS000G027082E0AtanP4 = N3.frac (56355020816773102263645352436304392784616815359407862390956191153287931248471939361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_abbb9a456eeb1475
  have hBridge3 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge10 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56355020816773102263645352436304392784616815359407862390956191153287931248471939361 : Int) * (487229026833147870441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (27457801949718148661067054881412558251944194675343238430377576810063420676834310718161907099962436328201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E0AtanP4 * (q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (27457801949718148661067054881412558251944194675343238430377576810063420676834310718161907099962436328201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27457801949718148661067054881412558251944194675343238430377576810063420676834310718161907099962436328201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (27457801949718148661067054881412558251944194675343238430377576810063420676834310718161907099962436328201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082E0AtanP4 * (q11EdgeS000G027082E0AtanDown ^ 2)) = q11EdgeS000G027082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E0AtanDown ^ 2) 4 q11EdgeS000G027082E0AtanP4 q11EdgeS000G027082E0AtanP5 q11EdgeS000G027082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a4c2db3bdd4589d0 : q11EdgeS000G027082E0AtanP6 = N3.frac (13378238122938483768053318587696258522415579279583039617853586030404977017464486849647819342855876730957371500160718502606641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanP6_exact : (q11EdgeS000G027082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G027082E0AtanP6 = N3.frac (13378238122938483768053318587696258522415579279583039617853586030404977017464486849647819342855876730957371500160718502606641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a4c2db3bdd4589d0
  have hBridge2 : q11EdgeS000G027082E0AtanP5 = N3.frac (27457801949718148661067054881412558251944194675343238430377576810063420676834310718161907099962436328201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84e77780f392f801
  have hBridge3 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22073264979 : Int) * (22073264979 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (487229026833147870441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082E0AtanDown ^ 2) = (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanDown) := pow_two q11EdgeS000G027082E0AtanDown
  have hBridge10 : (q11EdgeS000G027082E0AtanDown ^ 2) = N3.frac (487229026833147870441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27457801949718148661067054881412558251944194675343238430377576810063420676834310718161907099962436328201 : Int) * (487229026833147870441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13378238122938483768053318587696258522415579279583039617853586030404977017464486849647819342855876730957371500160718502606641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082E0AtanP5 * (q11EdgeS000G027082E0AtanDown ^ 2)) = N3.frac (13378238122938483768053318587696258522415579279583039617853586030404977017464486849647819342855876730957371500160718502606641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13378238122938483768053318587696258522415579279583039617853586030404977017464486849647819342855876730957371500160718502606641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13378238122938483768053318587696258522415579279583039617853586030404977017464486849647819342855876730957371500160718502606641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082E0AtanP5 * (q11EdgeS000G027082E0AtanDown ^ 2)) = q11EdgeS000G027082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082E0AtanDown ^ 2) 5 q11EdgeS000G027082E0AtanP5 q11EdgeS000G027082E0AtanP6 q11EdgeS000G027082E0AtanP5_exact hBridge19
def q11EdgeS000G027082E0AtanSeries : QI := ⟨((344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589 : Rat) / (5005 * 2 ^ 520)), ((344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G027082E0AtanShifted : QI := ⟨((344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589 : Rat) / (5005 * 2 ^ 520)), ((344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G027082E0AtanPositive : QI := ⟨((508119988237011743692769886548523006786491161830040684612740102733090209171860459184135902123557510005788277951478093820464031311183412481484389844634531136075120357790093673 : Rat) / (95462799072265625 * 2 ^ 520)), ((508119988237309754549025507579609542800212226477552000740880395047512666364352466347292056801967529220786738692546044184787403058315798534007478803362043371747400336141545111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G027082E0AtanValue : QI := ⟨((1705038525851 : Rat) / 1099511627776), ((1705038525853 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f55013b1b2932572 : q11EdgeS000G027082E0AtanSeries.lo = N3.frac (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4bf66e9637f63634 : q11EdgeS000G027082E0AtanSeries.hi = N3.frac (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanSeries_exact : atser q11EdgeS000G027082E0AtanRatio = q11EdgeS000G027082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082E0AtanRatio q11EdgeS000G027082E0AtanDown q11EdgeS000G027082E0AtanUp q11EdgeS000G027082E0AtanH0 q11EdgeS000G027082E0AtanP6 q11EdgeS000G027082E0AtanSeries
    q11EdgeS000G027082E0AtanDown_exact q11EdgeS000G027082E0AtanUp_exact q11EdgeS000G027082E0AtanH0_exact q11EdgeS000G027082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E0AtanDown = N3.frac (22073264979) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082E0AtanUp = N3.frac (5518316245) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G027082E0AtanH0 = N3.frac (994032676940483739783370619041383469903375775086163260902427705044849245670019979338830312833908822475384788918892014849477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e49cb989ad3d2e4
  have hBridge7 : q11EdgeS000G027082E0AtanP6 = N3.frac (13378238122938483768053318587696258522415579279583039617853586030404977017464486849647819342855876730957371500160718502606641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a4c2db3bdd4589d0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22073264979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22073264979 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (22073264979 : Int) * (994032676940483739783370619041383469903375775086163260902427705044849245670019979338830312833908822475384788918892014849477 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (21941546675892000600679223731863720297927685010086388214353997397845812478782619400170106719100333854825039150792686382859708620565983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanH0) = N3.frac (21941546675892000600679223731863720297927685010086388214353997397845812478782619400170106719100333854825039150792686382859708620565983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22073264979 : Int) * (13378238122938483768053318587696258522415579279583039617853586030404977017464486849647819342855876730957371500160718502606641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (295301395039780730328731276186525563532166092596018358119137103674501808386898728954537249184379417689782353476390280595064488998125539 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanP6) = N3.frac (295301395039780730328731276186525563532166092596018358119137103674501808386898728954537249184379417689782353476390280595064488998125539) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (295301395039780730328731276186525563532166092596018358119137103674501808386898728954537249184379417689782353476390280595064488998125539 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (295301395039780730328731276186525563532166092596018358119137103674501808386898728954537249184379417689782353476390280595064488998125539 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanP6) / (13 : Rat)) = N3.frac (295301395039780730328731276186525563532166092596018358119137103674501808386898728954537249184379417689782353476390280595064488998125539) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((21941546675892000600679223731863720297927685010086388214353997397845812478782619400170106719100333854825039150792686382859708620565983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (295301395039780730328731276186525563532166092596018358119137103674501808386898728954537249184379417689782353476390280595064488998125539 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanH0) - ((q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanP6) / (13 : Rat))) = N3.frac (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((21941546675892000600679223731863720297927685010086388214353997397845812478782619400170106719100333854825039150792686382859708620565983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (295301395039780730328731276186525563532166092596018358119137103674501808386898728954537249184379417689782353476390280595064488998125539 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (344834129883949928389880799820718812516449535397651023497910455631827966416745949847006676943900420109909910619140165720171099300084321765364433630387271275619 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanH0) + ((q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanP6) / (13 : Rat))) = N3.frac (344834129883949928389880799820718812516449535397651023497910455631827966416745949847006676943900420109909910619140165720171099300084321765364433630387271275619) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5518316245 : Int) * 1099511627776 - (22073264979 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G027082E0AtanUp - q11EdgeS000G027082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((344834129883949928389880799820718812516449535397651023497910455631827966416745949847006676943900420109909910619140165720171099300084321765364433630387271275619 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanH0) + ((q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G027082E0AtanUp - q11EdgeS000G027082E0AtanDown)) = N3.frac (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082E0AtanSeries.lo = N3.frac (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f55013b1b2932572
  have hBridge52 : q11EdgeS000G027082E0AtanSeries.hi = N3.frac (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bf66e9637f63634
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanH0) - ((q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanP6) / (13 : Rat))) = q11EdgeS000G027082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanH0) + ((q11EdgeS000G027082E0AtanDown * q11EdgeS000G027082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G027082E0AtanUp - q11EdgeS000G027082E0AtanDown)) = q11EdgeS000G027082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_11481616a04a9db8 : q11EdgeS000G027082E0AtanShifted.lo = N3.frac (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad944fedcceae257 : q11EdgeS000G027082E0AtanShifted.hi = N3.frac (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanShifted_exact : atanS q11EdgeS000G027082E0AtanReduced = q11EdgeS000G027082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082E0AtanReduced q11EdgeS000G027082E0AtanRatio q11EdgeS000G027082E0AtanIndex q11EdgeS000G027082E0AtanSeries q11EdgeS000G027082E0AtanShifted
    q11EdgeS000G027082E0AtanIndex_exact q11EdgeS000G027082E0AtanRatio_exact q11EdgeS000G027082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E0AtanSeries.lo = N3.frac (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f55013b1b2932572
  have hBridge5 : q11EdgeS000G027082E0AtanSeries.hi = N3.frac (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bf66e9637f63634
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082E0AtanSeries.lo) = N3.frac (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082E0AtanSeries.hi) = N3.frac (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082E0AtanShifted.lo = N3.frac (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11481616a04a9db8
  have hBridge17 : q11EdgeS000G027082E0AtanShifted.hi = N3.frac (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad944fedcceae257
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082E0AtanSeries.lo) = q11EdgeS000G027082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082E0AtanSeries.hi) = q11EdgeS000G027082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_432364aad195b6d3 : q11EdgeS000G027082E0AtanPositive.lo = N3.frac (508119988237011743692769886548523006786491161830040684612740102733090209171860459184135902123557510005788277951478093820464031311183412481484389844634531136075120357790093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e98160c8ec3a06fc : q11EdgeS000G027082E0AtanPositive.hi = N3.frac (508119988237309754549025507579609542800212226477552000740880395047512666364352466347292056801967529220786738692546044184787403058315798534007478803362043371747400336141545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082E0AtanPositive_exact : atanP q11EdgeS000G027082E0AtanMagnitude = q11EdgeS000G027082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082E0AtanMagnitude q11EdgeS000G027082E0AtanReduced q11EdgeS000G027082E0AtanShifted q11EdgeS000G027082E0AtanPositive
    q11EdgeS000G027082E0AtanReduced_exact q11EdgeS000G027082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E0AtanMagnitude = N3.frac (751979112137431145969) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (1 : Int) * 15096369862500000000 < (751979112137431145969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 736882742274931145968 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS000G027082E0AtanShifted.lo = N3.frac (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11481616a04a9db8
  have hBridge24 : q11EdgeS000G027082E0AtanShifted.hi = N3.frac (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad944fedcceae257
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (344834129899574279884212340938783706651564332757922757201948636241878046999670935399799603872602552155742687934795099510433739447676038883639271498345253606499 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508119988237011743692769886548523006786491161830040684612740102733090209171860459184135902123557510005788277951478093820464031311183412481484389844634531136075120357790093673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082E0AtanShifted.hi) = N3.frac (508119988237011743692769886548523006786491161830040684612740102733090209171860459184135902123557510005788277951478093820464031311183412481484389844634531136075120357790093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (344834129883949928389653417746538181354096412314987398813990687740529032280994214277177310551442508088614916937268193568549966887907501249306233973858714610589 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508119988237309754549025507579609542800212226477552000740880395047512666364352466347292056801967529220786738692546044184787403058315798534007478803362043371747400336141545111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082E0AtanShifted.lo) = N3.frac (508119988237309754549025507579609542800212226477552000740880395047512666364352466347292056801967529220786738692546044184787403058315798534007478803362043371747400336141545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082E0AtanPositive.lo = N3.frac (508119988237011743692769886548523006786491161830040684612740102733090209171860459184135902123557510005788277951478093820464031311183412481484389844634531136075120357790093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_432364aad195b6d3
  have hBridge46 : q11EdgeS000G027082E0AtanPositive.hi = N3.frac (508119988237309754549025507579609542800212226477552000740880395047512666364352466347292056801967529220786738692546044184787403058315798534007478803362043371747400336141545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e98160c8ec3a06fc
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (508119988237011743692769886548523006786491161830040684612740102733090209171860459184135902123557510005788277951478093820464031311183412481484389844634531136075120357790093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508119988237011743692769886548523006786491161830040684612740102733090209171860459184135902123557510005788277951478093820464031311183412481484389844634531136075120357790093673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082E0AtanShifted.hi) = q11EdgeS000G027082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (508119988237309754549025507579609542800212226477552000740880395047512666364352466347292056801967529220786738692546044184787403058315798534007478803362043371747400336141545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508119988237309754549025507579609542800212226477552000740880395047512666364352466347292056801967529220786738692546044184787403058315798534007478803362043371747400336141545111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082E0AtanShifted.lo) = q11EdgeS000G027082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082E0AtanValue_exact : atanI q11EdgeS000G027082E0AtanArgument = q11EdgeS000G027082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082E0AtanArgument q11EdgeS000G027082E0AtanMagnitude q11EdgeS000G027082E0AtanPositive q11EdgeS000G027082E0AtanValue
    q11EdgeS000G027082E0AtanMagnitude_exact q11EdgeS000G027082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E0AtanArgument = N3.frac (751979112137431145969) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (0 : Int) * 15096369862500000000 ≤ (751979112137431145969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751979112137431145969 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082E0AtanPositive.lo = N3.frac (508119988237011743692769886548523006786491161830040684612740102733090209171860459184135902123557510005788277951478093820464031311183412481484389844634531136075120357790093673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_432364aad195b6d3
  have hBridge10 : q11EdgeS000G027082E0AtanPositive.hi = N3.frac (508119988237309754549025507579609542800212226477552000740880395047512666364352466347292056801967529220786738692546044184787403058315798534007478803362043371747400336141545111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e98160c8ec3a06fc
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1705038525851 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (508119988237011743692769886548523006786491161830040684612740102733090209171860459184135902123557510005788277951478093820464031311183412481484389844634531136075120357790093673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 161930692445012198365715494722020842406845396959562842053569779704543074831673456551140076290703417001319279892086005886175688212113988977893896579716642808901416527748661248 rfl
  have hInt13 : (508119988237011743692769886548523006786491161830040684612740102733090209171860459184135902123557510005788277951478093820464031311183412481484389844634531136075120357790093673 : Int) * 1099511627776 < ((1705038525851 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 165735707405391602822604793930421832730040471849347943373707686241879918188434466392675259951119589129484477189082757221846959168129138866744289031979894791098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G027082E0AtanPositive.lo) = N3.frac (1705038525851) 1099511627776 := root129_rdn_cert (1705038525851 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1705038525853 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (508119988237309754549025507579609542800212226477552000740880395047512666364352466347292056801967529220786738692546044184787403058315798534007478803362043371747400336141545111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 161930694251145829417131916433272228674854391582306658949390622804685843642841177738762770679275693616568880512079949308451889608371433967395570847005597887319828135344603135 rfl
  have hInt17 : (508119988237309754549025507579609542800212226477552000740880395047512666364352466347292056801967529220786738692546044184787403058315798534007478803362043371747400336141545111 : Int) * 1099511627776 ≤ (1705038525853 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 165735705599257971771188372219170446462031477226604126477886843141737149377266745205052565562547312514234876569088813799570757771871693877242614764690939712680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G027082E0AtanPositive.hi) = N3.frac (1705038525853) 1099511627776 := root129_rup_cert (1705038525853 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082E0AtanValue.lo = N3.frac (1705038525851) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G027082E0AtanValue.hi = N3.frac (1705038525853) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705038525851 : Int) * 1099511627776 = (1705038525851 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082E0AtanPositive.lo) = q11EdgeS000G027082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705038525853 : Int) * 1099511627776 = (1705038525853 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082E0AtanPositive.hi) = q11EdgeS000G027082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082E0 : EV := ⟨⟨((-240680506139 : Rat) / 1099511627776), ((-30085063235 : Rat) / 137438953472)⟩, ⟨((482608987953 : Rat) / 549755813888), ((965217976013 : Rat) / 1099511627776)⟩, ⟨((1705038525851 : Rat) / 1099511627776), ((1705038525853 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G027082E0AtU_exact : edge q11EdgeS000G027082E0U q11EdgeS000G027082Y = q11EdgeS000G027082E0 := by
  refine q11Edge082_exact q11EdgeS000G027082E0U q11EdgeS000G027082Y q11EdgeS000G027082E0LogArgument q11EdgeS000G027082E0AtanArgument q11EdgeS000G027082E0LogValue q11EdgeS000G027082E0AtanValue q11EdgeS000G027082E0
    q11EdgeS000G027082E0LogArgument_exact q11EdgeS000G027082E0AtanArgument_exact q11EdgeS000G027082E0LogValue_exact q11EdgeS000G027082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082E0U = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge5 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (312639066994466405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312639066994466404999 rfl
  have hInt18 : (0 : Int) * 312639066994466405000 ≤ (751979112137431145969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751979112137431145969 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082E0LogValue.lo = N3.frac (482608987953) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G027082E0LogValue.hi = N3.frac (965217976013) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (482608987953 : Int) * (549755813888 : Int) = (482608987953 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.lo) = N3.frac (482608987953) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (965217976013 : Int) * (1099511627776 : Int) = (965217976013 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.hi) = N3.frac (965217976013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082E0AtanValue.lo = N3.frac (1705038525851) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G027082E0AtanValue.hi = N3.frac (1705038525853) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((482608987953 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67146825935 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.lo) - (1 : Rat)) = N3.frac (-67146825935) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34375028945745567294609686528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751979112137431145969 : Int) * (-67146825935 : Int) * (34375028945745567294609686528000 : Int) = (-10098602109889586991285603981203 : Int) * 312639066994466405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.lo) - (1 : Rat))) = N3.frac (-10098602109889586991285603981203) (34375028945745567294609686528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (1705038525851 : Int) * (2148439309109097955913105408 : Int) = (160874326350365397284296875 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082E0AtanValue.lo) = N3.frac (160874326350365397284296875) (2148439309109097955913105408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34375028945745567294609686528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34375028945745567294609686528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10098602109889586991285603981203 : Int) * 2148439309109097955913105408 + (160874326350365397284296875 : Int) * 34375028945745567294609686528000) * (34375028945745567294609686528000 : Int) = (-7524612888283740634736853981203 : Int) * 34375028945745567294609686528000 * 2148439309109097955913105408 := rfl
  have hBridge57 : ((q11EdgeS000G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082E0AtanValue.lo)) = N3.frac (-7524612888283740634736853981203) (34375028945745567294609686528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((965217976013 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134293651763 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.hi) - (1 : Rat)) = N3.frac (-134293651763) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751979112137431145969 : Int) * (-134293651763 : Int) * (343750289457455672946096865280000 : Int) = (-100986021018434104914150907193347 : Int) * 312639066994466405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.hi) - (1 : Rat))) = N3.frac (-100986021018434104914150907193347) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (1705038525853 : Int) * (2148439309109097955913105408 : Int) = (160874326350554101907578125 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082E0AtanValue.hi) = N3.frac (160874326350554101907578125) (2148439309109097955913105408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343750289457455672946096865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-100986021018434104914150907193347 : Int) * 2148439309109097955913105408 + (160874326350554101907578125 : Int) * 343750289457455672946096865280000) * (343750289457455672946096865280000 : Int) = (-75246128802345448608938407193347 : Int) * 343750289457455672946096865280000 * 2148439309109097955913105408 := rfl
  have hBridge77 : ((q11EdgeS000G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082E0AtanValue.hi)) = N3.frac (-75246128802345448608938407193347) (343750289457455672946096865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34375028945745567294609686528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-240680506139 : Int) * 34375028945745567294609686528000 ≤ (-7524612888283740634736853981203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23694202928630509721432958697472 rfl
  have hInt80 : (-7524612888283740634736853981203 : Int) * 1099511627776 < ((-240680506139 : Int)+1) * 34375028945745567294609686528000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10680826017115057573176727830527 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082E0AtanValue.lo))) = N3.frac (-240680506139) 1099511627776 := root129_rdn_cert (-240680506139 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343750289457455672946096865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-240680505880 : Int)-1) * 343750289457455672946096865280000 < (-75246128802345448608938407193347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51210825121056223537037184073727 rfl
  have hInt84 : (-75246128802345448608938407193347 : Int) * 1099511627776 ≤ (-240680505880 : Int) * 343750289457455672946096865280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292539464336399449409059681206272 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082E0AtanValue.hi))) = N3.frac (-240680505880) 1099511627776 := root129_rup_cert (-240680505880 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082E0.g.lo = N3.frac (-240680506139) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-240680506139 : Int) * 1099511627776 = (-240680506139 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082E0AtanValue.lo))) = q11EdgeS000G027082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082E0.g.hi = N3.frac (-30085063235) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-240680505880 : Int) * 137438953472 = (-30085063235 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082E0AtanValue.hi))) = q11EdgeS000G027082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082E0.l.lo = N3.frac (482608987953) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (482608987953 : Int) * 549755813888 = (482608987953 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.lo) = q11EdgeS000G027082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082E0.l.hi = N3.frac (965217976013) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (965217976013 : Int) * 1099511627776 = (965217976013 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082E0LogValue.hi) = q11EdgeS000G027082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082E0.a.lo = N3.frac (1705038525851) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1705038525851 : Int) * 1099511627776 = (1705038525851 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G027082E0AtanValue.lo = q11EdgeS000G027082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082E0.a.hi = N3.frac (1705038525853) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1705038525853 : Int) * 1099511627776 = (1705038525853 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G027082E0AtanValue.hi = q11EdgeS000G027082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082E0_exact : edge (q11EdgeS000G027082X) q11EdgeS000G027082Y = q11EdgeS000G027082E0 := by
  rw [q11EdgeS000G027082E0U_exact]
  exact q11EdgeS000G027082E0AtU_exact

end Li2Lean.P0.Q11Data
end
