/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G006.Coordinates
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
def q11EdgeS004G006082P03U : Rat := ((535844621443635822759 : Rat) / 339387098240923861250)
def q11EdgeS004G006082P03LogArgument : Rat := ((331191530794207386307553364413054862372081 : Rat) / 115183602452394504275228611919609251562500)
def q11EdgeS004G006082P03AtanArgument : Rat := ((178614873814545274253 : Rat) / 69969892306250000000)
theorem q11EdgeS004G006082P03U_exact : q11EdgeS004G006082X - pinnedEdge 3 = q11EdgeS004G006082P03U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (339387098240923861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 32 - (20 : Int) * 1357548392963695445000) * (339387098240923861250 : Int) = (535844621443635822759 : Int) * 1357548392963695445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G006082X - pinnedEdge 3) = N3.frac (535844621443635822759) (339387098240923861250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082P03U = N3.frac (535844621443635822759) (339387098240923861250) := rfl
  have hInt9 : (339387098240923861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (339387098240923861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (535844621443635822759 : Int) * 339387098240923861250 = (535844621443635822759 : Int) * 339387098240923861250 := rfl
  have hBridge12 : (q11EdgeS004G006082X - pinnedEdge 3) = q11EdgeS004G006082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082P03LogArgument_exact : q11EdgeS004G006082P03U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082P03LogArgument := by
  have hBridge1 : q11EdgeS004G006082P03U = N3.frac (535844621443635822759) (339387098240923861250) := rfl
  have hInt2 : (339387098240923861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (339387098240923861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (115183602452394504275228611919609251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535844621443635822759 : Int) * (535844621443635822759 : Int) * (115183602452394504275228611919609251562500 : Int) = (287129458330073379813451801913054862372081 : Int) * 339387098240923861250 * 339387098240923861250 := rfl
  have hBridge6 : (q11EdgeS004G006082P03U * q11EdgeS004G006082P03U) = N3.frac (287129458330073379813451801913054862372081) (115183602452394504275228611919609251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03U ^ 2) = (q11EdgeS004G006082P03U * q11EdgeS004G006082P03U) := pow_two q11EdgeS004G006082P03U
  have hBridge8 : (q11EdgeS004G006082P03U ^ 2) = N3.frac (287129458330073379813451801913054862372081) (115183602452394504275228611919609251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt10 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167927741535000000 : Int) * (167927741535000000 : Int) * (73717505569532482736146311628549921 : Int) = (28199726377045764156225000000000000 : Int) * 271509678592739089 * 271509678592739089 := rfl
  have hBridge14 : (q11EdgeS004G006082Y * q11EdgeS004G006082Y) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G006082Y ^ 2) = (q11EdgeS004G006082Y * q11EdgeS004G006082Y) := pow_two q11EdgeS004G006082Y
  have hBridge16 : (q11EdgeS004G006082Y ^ 2) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := hBridge15.trans hBridge14
  have hInt17 : (115183602452394504275228611919609251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (115183602452394504275228611919609251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((287129458330073379813451801913054862372081 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 115183602452394504275228611919609251562500) * (115183602452394504275228611919609251562500 : Int) = (331191530794207386307553364413054862372081 : Int) * 115183602452394504275228611919609251562500 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082P03U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (331191530794207386307553364413054862372081) (115183602452394504275228611919609251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082P03LogArgument = N3.frac (331191530794207386307553364413054862372081) (115183602452394504275228611919609251562500) := rfl
  have hInt23 : (115183602452394504275228611919609251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115183602452394504275228611919609251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (331191530794207386307553364413054862372081 : Int) * 115183602452394504275228611919609251562500 = (331191530794207386307553364413054862372081 : Int) * 115183602452394504275228611919609251562500 := rfl
  have hBridge26 : ((q11EdgeS004G006082P03U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082P03AtanArgument_exact : q11EdgeS004G006082P03U / q11EdgeS004G006082Y = q11EdgeS004G006082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G006082P03U = N3.frac (535844621443635822759) (339387098240923861250) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (339387098240923861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69969892306250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (535844621443635822759 : Int) * 271509678592739089 * (69969892306250000000 : Int) = (178614873814545274253 : Int) * 339387098240923861250 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082P03U / q11EdgeS004G006082Y) = N3.frac (178614873814545274253) (69969892306250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082P03AtanArgument = N3.frac (178614873814545274253) (69969892306250000000) := rfl
  have hInt10 : (69969892306250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (69969892306250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (178614873814545274253 : Int) * 69969892306250000000 = (178614873814545274253 : Int) * 69969892306250000000 := rfl
  have hBridge13 : (q11EdgeS004G006082P03U / q11EdgeS004G006082Y) = q11EdgeS004G006082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082P03LogK : Int := 2
def q11EdgeS004G006082P03LogDown : Rat := ((790366274747 : Rat) / 1099511627776)
def q11EdgeS004G006082P03LogUp : Rat := ((197591568687 : Rat) / 274877906944)
def q11EdgeS004G006082P03LogY : Rat := ((-309145353029 : Rat) / 1889877902523)
theorem q11EdgeS004G006082P03LogK_exact : logRed q11EdgeS004G006082P03LogArgument = q11EdgeS004G006082P03LogK := by
  have hBridge1 : q11EdgeS004G006082P03LogArgument = N3.frac (331191530794207386307553364413054862372081) (115183602452394504275228611919609251562500) := rfl
  have hInt2 : (115183602452394504275228611919609251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3869428583672130646271104592011242402321 : Int) * 331191530794207386307553364413054862372081 + (-11125906367226958516422739985532314456960 : Int) * 115183602452394504275228611919609251562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082P03LogArgument.num = (331191530794207386307553364413054862372081 : Int) ∧ q11EdgeS004G006082P03LogArgument.den = (115183602452394504275228611919609251562500 : Nat) := N3.canonical hInt2 (3869428583672130646271104592011242402321) (-11125906367226958516422739985532314456960) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 331191530794207386307553364413054862372081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (331191530794207386307553364413054862372081 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 331191530794207386307553364413054862372081 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 115183602452394504275228611919609251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (115183602452394504275228611919609251562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 115183602452394504275228611919609251562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (115183602452394504275228611919609251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (230367204904789008550457223839218503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (331191530794207386307553364413054862372081 : Int) * 1 * (230367204904789008550457223839218503125000 : Int) = (331191530794207386307553364413054862372081 : Int) * 115183602452394504275228611919609251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082P03LogArgument / pow2z (1 : Int)) = N3.frac (331191530794207386307553364413054862372081) (230367204904789008550457223839218503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (230367204904789008550457223839218503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230367204904789008550457223839218503124999 rfl
  have hInt41 : (4 : Int) * 230367204904789008550457223839218503125000 < (331191530794207386307553364413054862372081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72105772763466124720831197882290574616242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G006082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G006082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 331191530794207386307553364413054862372081 : Int) - (Nat.log2 115183602452394504275228611919609251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G006082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G006082P03LogDown_exact : rdn (q11EdgeS004G006082P03LogArgument / pow2z q11EdgeS004G006082P03LogK) = q11EdgeS004G006082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G006082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P03LogArgument = N3.frac (331191530794207386307553364413054862372081) (115183602452394504275228611919609251562500) := rfl
  have hInt10 : (115183602452394504275228611919609251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331191530794207386307553364413054862372081 : Int) * 1 * (460734409809578017100914447678437006250000 : Int) = (331191530794207386307553364413054862372081 : Int) * 115183602452394504275228611919609251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P03LogArgument / pow2z q11EdgeS004G006082P03LogK) = N3.frac (331191530794207386307553364413054862372081) (460734409809578017100914447678437006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (460734409809578017100914447678437006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (790366274747 : Int) * 460734409809578017100914447678437006250000 ≤ (331191530794207386307553364413054862372081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 210362374627641091025963362198776717771856 rfl
  have hInt18 : (331191530794207386307553364413054862372081 : Int) * 1099511627776 < ((790366274747 : Int)+1) * 460734409809578017100914447678437006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250372035181936926074951085479660288478143 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082P03LogArgument / pow2z q11EdgeS004G006082P03LogK)) = N3.frac (790366274747) 1099511627776 := root129_rdn_cert (790366274747 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P03LogDown = N3.frac (790366274747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790366274747 : Int) * 1099511627776 = (790366274747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082P03LogArgument / pow2z q11EdgeS004G006082P03LogK)) = q11EdgeS004G006082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P03LogUp_exact : rup (q11EdgeS004G006082P03LogArgument / pow2z q11EdgeS004G006082P03LogK) = q11EdgeS004G006082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G006082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P03LogArgument = N3.frac (331191530794207386307553364413054862372081) (115183602452394504275228611919609251562500) := rfl
  have hInt10 : (115183602452394504275228611919609251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331191530794207386307553364413054862372081 : Int) * 1 * (460734409809578017100914447678437006250000 : Int) = (331191530794207386307553364413054862372081 : Int) * 115183602452394504275228611919609251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P03LogArgument / pow2z q11EdgeS004G006082P03LogK) = N3.frac (331191530794207386307553364413054862372081) (460734409809578017100914447678437006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (460734409809578017100914447678437006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((790366274748 : Int)-1) * 460734409809578017100914447678437006250000 < (331191530794207386307553364413054862372081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210362374627641091025963362198776717771855 rfl
  have hInt18 : (331191530794207386307553364413054862372081 : Int) * 1099511627776 ≤ (790366274748 : Int) * 460734409809578017100914447678437006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250372035181936926074951085479660288478144 rfl
  have hBridge19 : (rup (q11EdgeS004G006082P03LogArgument / pow2z q11EdgeS004G006082P03LogK)) = N3.frac (790366274748) 1099511627776 := root129_rup_cert (790366274748 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P03LogUp = N3.frac (197591568687) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790366274748 : Int) * 274877906944 = (197591568687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082P03LogArgument / pow2z q11EdgeS004G006082P03LogK)) = q11EdgeS004G006082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P03LogY_exact : logCoordinate q11EdgeS004G006082P03LogDown = q11EdgeS004G006082P03LogY := by
  have hBridge1 : q11EdgeS004G006082P03LogDown = N3.frac (790366274747) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((790366274747 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-309145353029 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082P03LogDown - (1 : Rat)) = N3.frac (-309145353029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((790366274747 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1889877902523 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082P03LogDown + (1 : Rat)) = N3.frac (1889877902523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-309145353029 : Int) * 1099511627776 * (1889877902523 : Int) = (-309145353029 : Int) * 1099511627776 * (1889877902523 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082P03LogDown - (1 : Rat)) / (q11EdgeS004G006082P03LogDown + (1 : Rat))) = N3.frac (-309145353029) (1889877902523) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082P03LogDown = ((q11EdgeS004G006082P03LogDown - (1 : Rat)) / (q11EdgeS004G006082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082P03LogDown = N3.frac (-309145353029) (1889877902523) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt23 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-309145353029 : Int) * 1889877902523 = (-309145353029 : Int) * 1889877902523 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082P03LogDown = q11EdgeS004G006082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082P03LogH0 : Rat := ((25088518294923789657982416765140890003274999012201955991572677492542360643570752847392764316824439949163971261594713290786892 : Rat) / 24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985)
def q11EdgeS004G006082P03LogH1 : Rat := ((2358403288978901906782979484542799679650239064258124872662499933958837344145527448701461165914958227 : Rat) / 6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465)
def q11EdgeS004G006082P03LogH2 : Rat := ((397416825478389760043975354988142055176969901743421882500419967897115677792 : Rat) / 1949039776210807806777436596884035857463658505381384391685846738521775043585)
def q11EdgeS004G006082P03LogH3 : Rat := ((15922993866863071087235825681285824842858555723215 : Rat) / 109139812643855408369038511930102306546246215781973)
def q11EdgeS004G006082P03LogH4 : Rat := ((495656308575146890650548 : Rat) / 4365335927876896976380091)
def q11EdgeS004G006082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P03LogP1 : Rat := ((95570849299425039474841 : Rat) / 3571638486444733889765529)
def q11EdgeS004G006082P03LogP2 : Rat := ((9133787235813411558593491284528091113071975281 : Rat) / 12756601477853229549627878017804165700210596649841)
def q11EdgeS004G006082P03LogP3 : Rat := ((872923803446935551879422825432233302935719448875916489542670773405321 : Rat) / 45561968794538364314277738628457981083566042982941453312136677004405130889)
def q11EdgeS004G006082P03LogP4 : Rat := ((83426069269108001447027008861066355920154562594577138830722427407579499389508735947075028961 : Rat) / 162730881264767200195734067708951096493428828215491506219465468990591220095312436256324252765325281)
def q11EdgeS004G006082P03LogP5 : Rat := ((7973100293761315255119082749083265758011238875965150256434323310552322195858560240325366105909718057418608305870201 : Rat) / 581215878458310825859402893677045926068461295329834654684057776437262736376190204260651018646511819720574331464334506038649)
def q11EdgeS004G006082P03LogP6 : Rat := ((761995966624264172484730527976384679030247086415121863093991948805851262296015586227029537224562394125759771108314256784267249930551113041 : Rat) / 2075893000434487690610140908212269528667796015727178079541378935628077628316141594395148495472857453039823679803981320730018268904436884149221930321)
theorem q11EdgeS004G006082P03LogH6_exact : hsum (q11EdgeS004G006082P03LogY ^ 2) 6 0 = q11EdgeS004G006082P03LogH6 := by
  have hBridge1 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt2 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge6 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge8 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082P03LogH5_exact : hsum (q11EdgeS004G006082P03LogY ^ 2) 5 1 = q11EdgeS004G006082P03LogH5 := by
  have hBridge1 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt2 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge6 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge8 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95570849299425039474841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3571638486444733889765529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH6)) = q11EdgeS004G006082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P03LogY ^ 2) 5 0 q11EdgeS004G006082P03LogH6 q11EdgeS004G006082P03LogH5 q11EdgeS004G006082P03LogH6_exact hBridge32
theorem q11EdgeS004G006082P03LogH4_exact : hsum (q11EdgeS004G006082P03LogY ^ 2) 4 2 = q11EdgeS004G006082P03LogH4 := by
  have hBridge1 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt2 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge6 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge8 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P03LogH4 = N3.frac (495656308575146890650548) (4365335927876896976380091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39288023350892072787420819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95570849299425039474841 : Int) * (1 : Int) * (39288023350892072787420819 : Int) = (95570849299425039474841 : Int) * 3571638486444733889765529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH5) = N3.frac (95570849299425039474841) (39288023350892072787420819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39288023350892072787420819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4365335927876896976380091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39288023350892072787420819 + (95570849299425039474841 : Int) * 9) * (4365335927876896976380091 : Int) = (495656308575146890650548 : Int) * 9 * 39288023350892072787420819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH5)) = N3.frac (495656308575146890650548) (4365335927876896976380091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4365335927876896976380091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4365335927876896976380091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (495656308575146890650548 : Int) * 4365335927876896976380091 = (495656308575146890650548 : Int) * 4365335927876896976380091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH5)) = q11EdgeS004G006082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P03LogY ^ 2) 4 1 q11EdgeS004G006082P03LogH5 q11EdgeS004G006082P03LogH4 q11EdgeS004G006082P03LogH5_exact hBridge32
theorem q11EdgeS004G006082P03LogH3_exact : hsum (q11EdgeS004G006082P03LogY ^ 2) 3 3 = q11EdgeS004G006082P03LogH3 := by
  have hBridge1 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt2 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge6 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge8 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P03LogH3 = N3.frac (15922993866863071087235825681285824842858555723215) (109139812643855408369038511930102306546246215781973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P03LogH4 = N3.frac (495656308575146890650548) (4365335927876896976380091) := rfl
  have hInt19 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4365335927876896976380091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15591401806265058338434073132871758078035173683139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95570849299425039474841 : Int) * (495656308575146890650548 : Int) * (15591401806265058338434073132871758078035173683139 : Int) = (47370294371144678400250364059152394974768862868 : Int) * 3571638486444733889765529 * 4365335927876896976380091 := rfl
  have hBridge23 : ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH4) = N3.frac (47370294371144678400250364059152394974768862868) (15591401806265058338434073132871758078035173683139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15591401806265058338434073132871758078035173683139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109139812643855408369038511930102306546246215781973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15591401806265058338434073132871758078035173683139 + (47370294371144678400250364059152394974768862868 : Int) * 7) * (109139812643855408369038511930102306546246215781973 : Int) = (15922993866863071087235825681285824842858555723215 : Int) * 7 * 15591401806265058338434073132871758078035173683139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH4)) = N3.frac (15922993866863071087235825681285824842858555723215) (109139812643855408369038511930102306546246215781973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109139812643855408369038511930102306546246215781973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109139812643855408369038511930102306546246215781973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15922993866863071087235825681285824842858555723215 : Int) * 109139812643855408369038511930102306546246215781973 = (15922993866863071087235825681285824842858555723215 : Int) * 109139812643855408369038511930102306546246215781973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH4)) = q11EdgeS004G006082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P03LogY ^ 2) 3 2 q11EdgeS004G006082P03LogH4 q11EdgeS004G006082P03LogH3 q11EdgeS004G006082P03LogH4_exact hBridge32
theorem q11EdgeS004G006082P03LogH2_exact : hsum (q11EdgeS004G006082P03LogY ^ 2) 2 4 = q11EdgeS004G006082P03LogH2 := by
  have hBridge1 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt2 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge6 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge8 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P03LogH2 = N3.frac (397416825478389760043975354988142055176969901743421882500419967897115677792) (1949039776210807806777436596884035857463658505381384391685846738521775043585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P03LogH3 = N3.frac (15922993866863071087235825681285824842858555723215) (109139812643855408369038511930102306546246215781973) := rfl
  have hInt19 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109139812643855408369038511930102306546246215781973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (389807955242161561355487319376807171492731701076276878337169347704355008717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95570849299425039474841 : Int) * (15922993866863071087235825681285824842858555723215 : Int) * (389807955242161561355487319376807171492731701076276878337169347704355008717 : Int) = (1521774047245639737697607122266976736847640133429000832650124038552133815 : Int) * 3571638486444733889765529 * 109139812643855408369038511930102306546246215781973 := rfl
  have hBridge23 : ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH3) = N3.frac (1521774047245639737697607122266976736847640133429000832650124038552133815) (389807955242161561355487319376807171492731701076276878337169347704355008717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (389807955242161561355487319376807171492731701076276878337169347704355008717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1949039776210807806777436596884035857463658505381384391685846738521775043585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 389807955242161561355487319376807171492731701076276878337169347704355008717 + (1521774047245639737697607122266976736847640133429000832650124038552133815 : Int) * 5) * (1949039776210807806777436596884035857463658505381384391685846738521775043585 : Int) = (397416825478389760043975354988142055176969901743421882500419967897115677792 : Int) * 5 * 389807955242161561355487319376807171492731701076276878337169347704355008717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH3)) = N3.frac (397416825478389760043975354988142055176969901743421882500419967897115677792) (1949039776210807806777436596884035857463658505381384391685846738521775043585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1949039776210807806777436596884035857463658505381384391685846738521775043585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1949039776210807806777436596884035857463658505381384391685846738521775043585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (397416825478389760043975354988142055176969901743421882500419967897115677792 : Int) * 1949039776210807806777436596884035857463658505381384391685846738521775043585 = (397416825478389760043975354988142055176969901743421882500419967897115677792 : Int) * 1949039776210807806777436596884035857463658505381384391685846738521775043585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH3)) = q11EdgeS004G006082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P03LogY ^ 2) 2 3 q11EdgeS004G006082P03LogH3 q11EdgeS004G006082P03LogH2 q11EdgeS004G006082P03LogH3_exact hBridge32
theorem q11EdgeS004G006082P03LogH1_exact : hsum (q11EdgeS004G006082P03LogY ^ 2) 1 5 = q11EdgeS004G006082P03LogH1 := by
  have hBridge1 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt2 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge6 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge8 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P03LogH1 = N3.frac (2358403288978901906782979484542799679650239064258124872662499933958837344145527448701461165914958227) (6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P03LogH2 = N3.frac (397416825478389760043975354988142055176969901743421882500419967897115677792) (1949039776210807806777436596884035857463658505381384391685846738521775043585) := rfl
  have hInt19 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1949039776210807806777436596884035857463658505381384391685846738521775043585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95570849299425039474841 : Int) * (397416825478389760043975354988142055176969901743421882500419967897115677792 : Int) * (6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 : Int) = (37981463536851089177141852396645155577272439703894135829381209463369946490146413194615339446431072 : Int) * 3571638486444733889765529 * 1949039776210807806777436596884035857463658505381384391685846738521775043585 := rfl
  have hBridge23 : ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH2) = N3.frac (37981463536851089177141852396645155577272439703894135829381209463369946490146413194615339446431072) (6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 + (37981463536851089177141852396645155577272439703894135829381209463369946490146413194615339446431072 : Int) * 3) * (6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 : Int) = (2358403288978901906782979484542799679650239064258124872662499933958837344145527448701461165914958227 : Int) * 3 * 6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH2)) = N3.frac (2358403288978901906782979484542799679650239064258124872662499933958837344145527448701461165914958227) (6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2358403288978901906782979484542799679650239064258124872662499933958837344145527448701461165914958227 : Int) * 6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 = (2358403288978901906782979484542799679650239064258124872662499933958837344145527448701461165914958227 : Int) * 6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH2)) = q11EdgeS004G006082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P03LogY ^ 2) 1 4 q11EdgeS004G006082P03LogH2 q11EdgeS004G006082P03LogH1 q11EdgeS004G006082P03LogH2_exact hBridge32
theorem q11EdgeS004G006082P03LogH0_exact : hsum (q11EdgeS004G006082P03LogY ^ 2) 0 6 = q11EdgeS004G006082P03LogH0 := by
  have hBridge1 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt2 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge6 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge8 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P03LogH0 = N3.frac (25088518294923789657982416765140890003274999012201955991572677492542360643570752847392764316824439949163971261594713290786892) (24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P03LogH1 = N3.frac (2358403288978901906782979484542799679650239064258124872662499933958837344145527448701461165914958227) (6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465) := rfl
  have hInt19 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95570849299425039474841 : Int) * (2358403288978901906782979484542799679650239064258124872662499933958837344145527448701461165914958227 : Int) * (24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 : Int) = (225394605318270996219070757845036499235265823092362430087983722726121365255949665131581852501434327783847082287070532466907 : Int) * 3571638486444733889765529 * 6961265476326152452817512896438463572218899873662692210499356173486402192966143106520537479405581465 := rfl
  have hBridge23 : ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH1) = N3.frac (225394605318270996219070757845036499235265823092362430087983722726121365255949665131581852501434327783847082287070532466907) (24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 + (225394605318270996219070757845036499235265823092362430087983722726121365255949665131581852501434327783847082287070532466907 : Int) * 1) * (24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 : Int) = (25088518294923789657982416765140890003274999012201955991572677492542360643570752847392764316824439949163971261594713290786892 : Int) * 1 * 24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH1)) = N3.frac (25088518294923789657982416765140890003274999012201955991572677492542360643570752847392764316824439949163971261594713290786892) (24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25088518294923789657982416765140890003274999012201955991572677492542360643570752847392764316824439949163971261594713290786892 : Int) * 24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 = (25088518294923789657982416765140890003274999012201955991572677492542360643570752847392764316824439949163971261594713290786892 : Int) * 24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P03LogY ^ 2) * q11EdgeS004G006082P03LogH1)) = q11EdgeS004G006082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P03LogY ^ 2) 0 5 q11EdgeS004G006082P03LogH1 q11EdgeS004G006082P03LogH0 q11EdgeS004G006082P03LogH1_exact hBridge32
theorem q11EdgeS004G006082P03LogP0_exact : (q11EdgeS004G006082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P03LogP0 := by
  have hBridge1 : q11EdgeS004G006082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082P03LogP1_exact : (q11EdgeS004G006082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P03LogP1 := by
  have hBridge1 : q11EdgeS004G006082P03LogP1 = N3.frac (95570849299425039474841) (3571638486444733889765529) := rfl
  have hBridge2 : q11EdgeS004G006082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt4 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge8 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge10 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95570849299425039474841 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1 * 3571638486444733889765529 := rfl
  have hBridge15 : (q11EdgeS004G006082P03LogP0 * (q11EdgeS004G006082P03LogY ^ 2)) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95570849299425039474841 : Int) * 3571638486444733889765529 = (95570849299425039474841 : Int) * 3571638486444733889765529 := rfl
  have hBridge19 : (q11EdgeS004G006082P03LogP0 * (q11EdgeS004G006082P03LogY ^ 2)) = q11EdgeS004G006082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P03LogY ^ 2) 0 q11EdgeS004G006082P03LogP0 q11EdgeS004G006082P03LogP1 q11EdgeS004G006082P03LogP0_exact hBridge19
theorem q11EdgeS004G006082P03LogP2_exact : (q11EdgeS004G006082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P03LogP2 := by
  have hBridge1 : q11EdgeS004G006082P03LogP2 = N3.frac (9133787235813411558593491284528091113071975281) (12756601477853229549627878017804165700210596649841) := rfl
  have hBridge2 : q11EdgeS004G006082P03LogP1 = N3.frac (95570849299425039474841) (3571638486444733889765529) := rfl
  have hBridge3 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt4 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge8 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge10 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge9.trans hBridge8
  have hInt11 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12756601477853229549627878017804165700210596649841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95570849299425039474841 : Int) * (95570849299425039474841 : Int) * (12756601477853229549627878017804165700210596649841 : Int) = (9133787235813411558593491284528091113071975281 : Int) * 3571638486444733889765529 * 3571638486444733889765529 := rfl
  have hBridge15 : (q11EdgeS004G006082P03LogP1 * (q11EdgeS004G006082P03LogY ^ 2)) = N3.frac (9133787235813411558593491284528091113071975281) (12756601477853229549627878017804165700210596649841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12756601477853229549627878017804165700210596649841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12756601477853229549627878017804165700210596649841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9133787235813411558593491284528091113071975281 : Int) * 12756601477853229549627878017804165700210596649841 = (9133787235813411558593491284528091113071975281 : Int) * 12756601477853229549627878017804165700210596649841 := rfl
  have hBridge19 : (q11EdgeS004G006082P03LogP1 * (q11EdgeS004G006082P03LogY ^ 2)) = q11EdgeS004G006082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P03LogY ^ 2) 1 q11EdgeS004G006082P03LogP1 q11EdgeS004G006082P03LogP2 q11EdgeS004G006082P03LogP1_exact hBridge19
theorem q11EdgeS004G006082P03LogP3_exact : (q11EdgeS004G006082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P03LogP3 := by
  have hBridge1 : q11EdgeS004G006082P03LogP3 = N3.frac (872923803446935551879422825432233302935719448875916489542670773405321) (45561968794538364314277738628457981083566042982941453312136677004405130889) := rfl
  have hBridge2 : q11EdgeS004G006082P03LogP2 = N3.frac (9133787235813411558593491284528091113071975281) (12756601477853229549627878017804165700210596649841) := rfl
  have hBridge3 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt4 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge8 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge10 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge9.trans hBridge8
  have hInt11 : (12756601477853229549627878017804165700210596649841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45561968794538364314277738628457981083566042982941453312136677004405130889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9133787235813411558593491284528091113071975281 : Int) * (95570849299425039474841 : Int) * (45561968794538364314277738628457981083566042982941453312136677004405130889 : Int) = (872923803446935551879422825432233302935719448875916489542670773405321 : Int) * 12756601477853229549627878017804165700210596649841 * 3571638486444733889765529 := rfl
  have hBridge15 : (q11EdgeS004G006082P03LogP2 * (q11EdgeS004G006082P03LogY ^ 2)) = N3.frac (872923803446935551879422825432233302935719448875916489542670773405321) (45561968794538364314277738628457981083566042982941453312136677004405130889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45561968794538364314277738628457981083566042982941453312136677004405130889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45561968794538364314277738628457981083566042982941453312136677004405130889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (872923803446935551879422825432233302935719448875916489542670773405321 : Int) * 45561968794538364314277738628457981083566042982941453312136677004405130889 = (872923803446935551879422825432233302935719448875916489542670773405321 : Int) * 45561968794538364314277738628457981083566042982941453312136677004405130889 := rfl
  have hBridge19 : (q11EdgeS004G006082P03LogP2 * (q11EdgeS004G006082P03LogY ^ 2)) = q11EdgeS004G006082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P03LogY ^ 2) 2 q11EdgeS004G006082P03LogP2 q11EdgeS004G006082P03LogP3 q11EdgeS004G006082P03LogP2_exact hBridge19
theorem q11EdgeS004G006082P03LogP4_exact : (q11EdgeS004G006082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P03LogP4 := by
  have hBridge1 : q11EdgeS004G006082P03LogP4 = N3.frac (83426069269108001447027008861066355920154562594577138830722427407579499389508735947075028961) (162730881264767200195734067708951096493428828215491506219465468990591220095312436256324252765325281) := rfl
  have hBridge2 : q11EdgeS004G006082P03LogP3 = N3.frac (872923803446935551879422825432233302935719448875916489542670773405321) (45561968794538364314277738628457981083566042982941453312136677004405130889) := rfl
  have hBridge3 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt4 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge8 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge10 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge9.trans hBridge8
  have hInt11 : (45561968794538364314277738628457981083566042982941453312136677004405130889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (162730881264767200195734067708951096493428828215491506219465468990591220095312436256324252765325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872923803446935551879422825432233302935719448875916489542670773405321 : Int) * (95570849299425039474841 : Int) * (162730881264767200195734067708951096493428828215491506219465468990591220095312436256324252765325281 : Int) = (83426069269108001447027008861066355920154562594577138830722427407579499389508735947075028961 : Int) * 45561968794538364314277738628457981083566042982941453312136677004405130889 * 3571638486444733889765529 := rfl
  have hBridge15 : (q11EdgeS004G006082P03LogP3 * (q11EdgeS004G006082P03LogY ^ 2)) = N3.frac (83426069269108001447027008861066355920154562594577138830722427407579499389508735947075028961) (162730881264767200195734067708951096493428828215491506219465468990591220095312436256324252765325281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162730881264767200195734067708951096493428828215491506219465468990591220095312436256324252765325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (162730881264767200195734067708951096493428828215491506219465468990591220095312436256324252765325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83426069269108001447027008861066355920154562594577138830722427407579499389508735947075028961 : Int) * 162730881264767200195734067708951096493428828215491506219465468990591220095312436256324252765325281 = (83426069269108001447027008861066355920154562594577138830722427407579499389508735947075028961 : Int) * 162730881264767200195734067708951096493428828215491506219465468990591220095312436256324252765325281 := rfl
  have hBridge19 : (q11EdgeS004G006082P03LogP3 * (q11EdgeS004G006082P03LogY ^ 2)) = q11EdgeS004G006082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P03LogY ^ 2) 3 q11EdgeS004G006082P03LogP3 q11EdgeS004G006082P03LogP4 q11EdgeS004G006082P03LogP3_exact hBridge19
theorem q11EdgeS004G006082P03LogP5_exact : (q11EdgeS004G006082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P03LogP5 := by
  have hBridge1 : q11EdgeS004G006082P03LogP5 = N3.frac (7973100293761315255119082749083265758011238875965150256434323310552322195858560240325366105909718057418608305870201) (581215878458310825859402893677045926068461295329834654684057776437262736376190204260651018646511819720574331464334506038649) := rfl
  have hBridge2 : q11EdgeS004G006082P03LogP4 = N3.frac (83426069269108001447027008861066355920154562594577138830722427407579499389508735947075028961) (162730881264767200195734067708951096493428828215491506219465468990591220095312436256324252765325281) := rfl
  have hBridge3 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt4 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge8 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge10 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge9.trans hBridge8
  have hInt11 : (162730881264767200195734067708951096493428828215491506219465468990591220095312436256324252765325281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (581215878458310825859402893677045926068461295329834654684057776437262736376190204260651018646511819720574331464334506038649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83426069269108001447027008861066355920154562594577138830722427407579499389508735947075028961 : Int) * (95570849299425039474841 : Int) * (581215878458310825859402893677045926068461295329834654684057776437262736376190204260651018646511819720574331464334506038649 : Int) = (7973100293761315255119082749083265758011238875965150256434323310552322195858560240325366105909718057418608305870201 : Int) * 162730881264767200195734067708951096493428828215491506219465468990591220095312436256324252765325281 * 3571638486444733889765529 := rfl
  have hBridge15 : (q11EdgeS004G006082P03LogP4 * (q11EdgeS004G006082P03LogY ^ 2)) = N3.frac (7973100293761315255119082749083265758011238875965150256434323310552322195858560240325366105909718057418608305870201) (581215878458310825859402893677045926068461295329834654684057776437262736376190204260651018646511819720574331464334506038649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (581215878458310825859402893677045926068461295329834654684057776437262736376190204260651018646511819720574331464334506038649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (581215878458310825859402893677045926068461295329834654684057776437262736376190204260651018646511819720574331464334506038649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7973100293761315255119082749083265758011238875965150256434323310552322195858560240325366105909718057418608305870201 : Int) * 581215878458310825859402893677045926068461295329834654684057776437262736376190204260651018646511819720574331464334506038649 = (7973100293761315255119082749083265758011238875965150256434323310552322195858560240325366105909718057418608305870201 : Int) * 581215878458310825859402893677045926068461295329834654684057776437262736376190204260651018646511819720574331464334506038649 := rfl
  have hBridge19 : (q11EdgeS004G006082P03LogP4 * (q11EdgeS004G006082P03LogY ^ 2)) = q11EdgeS004G006082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P03LogY ^ 2) 4 q11EdgeS004G006082P03LogP4 q11EdgeS004G006082P03LogP5 q11EdgeS004G006082P03LogP4_exact hBridge19
theorem q11EdgeS004G006082P03LogP6_exact : (q11EdgeS004G006082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P03LogP6 := by
  have hBridge1 : q11EdgeS004G006082P03LogP6 = N3.frac (761995966624264172484730527976384679030247086415121863093991948805851262296015586227029537224562394125759771108314256784267249930551113041) (2075893000434487690610140908212269528667796015727178079541378935628077628316141594395148495472857453039823679803981320730018268904436884149221930321) := rfl
  have hBridge2 : q11EdgeS004G006082P03LogP5 = N3.frac (7973100293761315255119082749083265758011238875965150256434323310552322195858560240325366105909718057418608305870201) (581215878458310825859402893677045926068461295329834654684057776437262736376190204260651018646511819720574331464334506038649) := rfl
  have hBridge3 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hInt4 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge8 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge10 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge9.trans hBridge8
  have hInt11 : (581215878458310825859402893677045926068461295329834654684057776437262736376190204260651018646511819720574331464334506038649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2075893000434487690610140908212269528667796015727178079541378935628077628316141594395148495472857453039823679803981320730018268904436884149221930321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7973100293761315255119082749083265758011238875965150256434323310552322195858560240325366105909718057418608305870201 : Int) * (95570849299425039474841 : Int) * (2075893000434487690610140908212269528667796015727178079541378935628077628316141594395148495472857453039823679803981320730018268904436884149221930321 : Int) = (761995966624264172484730527976384679030247086415121863093991948805851262296015586227029537224562394125759771108314256784267249930551113041 : Int) * 581215878458310825859402893677045926068461295329834654684057776437262736376190204260651018646511819720574331464334506038649 * 3571638486444733889765529 := rfl
  have hBridge15 : (q11EdgeS004G006082P03LogP5 * (q11EdgeS004G006082P03LogY ^ 2)) = N3.frac (761995966624264172484730527976384679030247086415121863093991948805851262296015586227029537224562394125759771108314256784267249930551113041) (2075893000434487690610140908212269528667796015727178079541378935628077628316141594395148495472857453039823679803981320730018268904436884149221930321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2075893000434487690610140908212269528667796015727178079541378935628077628316141594395148495472857453039823679803981320730018268904436884149221930321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2075893000434487690610140908212269528667796015727178079541378935628077628316141594395148495472857453039823679803981320730018268904436884149221930321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (761995966624264172484730527976384679030247086415121863093991948805851262296015586227029537224562394125759771108314256784267249930551113041 : Int) * 2075893000434487690610140908212269528667796015727178079541378935628077628316141594395148495472857453039823679803981320730018268904436884149221930321 = (761995966624264172484730527976384679030247086415121863093991948805851262296015586227029537224562394125759771108314256784267249930551113041 : Int) * 2075893000434487690610140908212269528667796015727178079541378935628077628316141594395148495472857453039823679803981320730018268904436884149221930321 := rfl
  have hBridge19 : (q11EdgeS004G006082P03LogP5 * (q11EdgeS004G006082P03LogY ^ 2)) = q11EdgeS004G006082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P03LogY ^ 2) 5 q11EdgeS004G006082P03LogP5 q11EdgeS004G006082P03LogP6 q11EdgeS004G006082P03LogP5_exact hBridge19
def q11EdgeS004G006082P03LogPositive : QI := ⟨((145158824239 : Rat) / 137438953472), ((580635297093 : Rat) / 549755813888)⟩
theorem q11EdgeS004G006082P03LogPositive_exact : logPos q11EdgeS004G006082P03LogArgument q11EdgeS004G006082P03LogK = q11EdgeS004G006082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082P03LogArgument q11EdgeS004G006082P03LogK q11EdgeS004G006082P03LogDown q11EdgeS004G006082P03LogUp q11EdgeS004G006082P03LogY q11EdgeS004G006082P03LogH0 q11EdgeS004G006082P03LogP6 q11EdgeS004G006082P03LogPositive
    q11EdgeS004G006082P03LogDown_exact q11EdgeS004G006082P03LogUp_exact q11EdgeS004G006082P03LogY_exact q11EdgeS004G006082P03LogH0_exact q11EdgeS004G006082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P03LogDown = N3.frac (790366274747) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P03LogUp = N3.frac (197591568687) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G006082P03LogY = N3.frac (-309145353029) (1889877902523) := rfl
  have hBridge7 : q11EdgeS004G006082P03LogH0 = N3.frac (25088518294923789657982416765140890003274999012201955991572677492542360643570752847392764316824439949163971261594713290786892) (24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985) := rfl
  have hBridge8 : q11EdgeS004G006082P03LogP6 = N3.frac (761995966624264172484730527976384679030247086415121863093991948805851262296015586227029537224562394125759771108314256784267249930551113041) (2075893000434487690610140908212269528667796015727178079541378935628077628316141594395148495472857453039823679803981320730018268904436884149221930321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (790366274747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790366274746 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1889877902523 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1889877902522 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-309145353029 : Int) * 1 < (0 : Int) * 1889877902523 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309145353028 rfl
  have hBridge16 : q11EdgeS004G006082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G006082P03LogY) = N3.frac (309145353029) (1889877902523) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-309145353029) (1889877902523))
  have hInt18 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-309145353029 : Int) * (25088518294923789657982416765140890003274999012201955991572677492542360643570752847392764316824439949163971261594713290786892 : Int) * (46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155 : Int) = (-7755998845258740092467513398734088620985706535796799963659057132342770595893716028146543086944885492299506709073308149800352060545695868 : Int) * 1889877902523 * 24863123689605518661763346007295853504039733189109593561484693769816239278314803182261182464323005621380124179307642758319985 := rfl
  have hBridge22 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogH0) = N3.frac (-7755998845258740092467513398734088620985706535796799963659057132342770595893716028146543086944885492299506709073308149800352060545695868) (46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7755998845258740092467513398734088620985706535796799963659057132342770595893716028146543086944885492299506709073308149800352060545695868 : Int) * (46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155 : Int) = (-15511997690517480184935026797468177241971413071593599927318114264685541191787432056293086173889770984599013418146616299600704121091391736 : Int) * 1 * 46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogH0)) = N3.frac (-15511997690517480184935026797468177241971413071593599927318114264685541191787432056293086173889770984599013418146616299600704121091391736) (46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2075893000434487690610140908212269528667796015727178079541378935628077628316141594395148495472857453039823679803981320730018268904436884149221930321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3923184309523306724402355261725682202492240152659695629569364480651925583828730068759780251471363004428269946377695774205918265200588571744369087017484736099883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309145353029 : Int) * (761995966624264172484730527976384679030247086415121863093991948805851262296015586227029537224562394125759771108314256784267249930551113041 : Int) * (3923184309523306724402355261725682202492240152659695629569364480651925583828730068759780251471363004428269946377695774205918265200588571744369087017484736099883 : Int) = (235567512108732249000148567183193002573912588898901518410248347222468583463367015504241436427297838182045440262126045510646057272863199573588830751189 : Int) * 1889877902523 * 2075893000434487690610140908212269528667796015727178079541378935628077628316141594395148495472857453039823679803981320730018268904436884149221930321 := rfl
  have hBridge32 : ((-q11EdgeS004G006082P03LogY) * q11EdgeS004G006082P03LogP6) = N3.frac (235567512108732249000148567183193002573912588898901518410248347222468583463367015504241436427297838182045440262126045510646057272863199573588830751189) (3923184309523306724402355261725682202492240152659695629569364480651925583828730068759780251471363004428269946377695774205918265200588571744369087017484736099883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1889877902523 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-309145353029 : Int) * (-309145353029 : Int) * (3571638486444733889765529 : Int) = (95570849299425039474841 : Int) * 1889877902523 * 1889877902523 := rfl
  have hBridge37 : (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) = N3.frac (95570849299425039474841) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G006082P03LogY ^ 2) = (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogY) := pow_two q11EdgeS004G006082P03LogY
  have hBridge39 : (q11EdgeS004G006082P03LogY ^ 2) = N3.frac (95570849299425039474841) (3571638486444733889765529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3571638486444733889765529 - (95570849299425039474841 : Int) * 1) * (3571638486444733889765529 : Int) = (3476067637145308850290688 : Int) * 1 * 3571638486444733889765529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G006082P03LogY ^ 2)) = N3.frac (3476067637145308850290688) (3571638486444733889765529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3923184309523306724402355261725682202492240152659695629569364480651925583828730068759780251471363004428269946377695774205918265200588571744369087017484736099883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3571638486444733889765529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3818206703911114951530285984881648611577145321824662203042460484308117128910888599028320792953171993308696543306945048885452535103510967522257651536874780491776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3476067637145308850290688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (235567512108732249000148567183193002573912588898901518410248347222468583463367015504241436427297838182045440262126045510646057272863199573588830751189 : Int) * 3571638486444733889765529 * (3818206703911114951530285984881648611577145321824662203042460484308117128910888599028320792953171993308696543306945048885452535103510967522257651536874780491776 : Int) = (235567512108732249000148567183193002573912588898901518410248347222468583463367015504241436427297838182045440262126045510646057272863199573588830751189 : Int) * 3923184309523306724402355261725682202492240152659695629569364480651925583828730068759780251471363004428269946377695774205918265200588571744369087017484736099883 * (3476067637145308850290688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G006082P03LogY) * q11EdgeS004G006082P03LogP6) / ((1 : Rat) - (q11EdgeS004G006082P03LogY ^ 2))) = N3.frac (235567512108732249000148567183193002573912588898901518410248347222468583463367015504241436427297838182045440262126045510646057272863199573588830751189) (3818206703911114951530285984881648611577145321824662203042460484308117128910888599028320792953171993308696543306945048885452535103510967522257651536874780491776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3818206703911114951530285984881648611577145321824662203042460484308117128910888599028320792953171993308696543306945048885452535103510967522257651536874780491776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1909103351955557475765142992440824305788572660912331101521230242154058564455444299514160396476585996654348271653472524442726267551755483761128825768437390245888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (235567512108732249000148567183193002573912588898901518410248347222468583463367015504241436427297838182045440262126045510646057272863199573588830751189 : Int) * (1909103351955557475765142992440824305788572660912331101521230242154058564455444299514160396476585996654348271653472524442726267551755483761128825768437390245888 : Int) = (235567512108732249000148567183193002573912588898901518410248347222468583463367015504241436427297838182045440262126045510646057272863199573588830751189 : Int) * 1 * 3818206703911114951530285984881648611577145321824662203042460484308117128910888599028320792953171993308696543306945048885452535103510967522257651536874780491776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G006082P03LogY) * q11EdgeS004G006082P03LogP6) / ((1 : Rat) - (q11EdgeS004G006082P03LogY ^ 2)))) = N3.frac (235567512108732249000148567183193002573912588898901518410248347222468583463367015504241436427297838182045440262126045510646057272863199573588830751189) (1909103351955557475765142992440824305788572660912331101521230242154058564455444299514160396476585996654348271653472524442726267551755483761128825768437390245888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G006082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G006082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G006082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G006082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((197591568687 : Int) * 1099511627776 - (790366274747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G006082P03LogUp - q11EdgeS004G006082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (790366274747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (790366274747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (790366274747 : Int) = (1 : Int) * 1099511627776 * (790366274747 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G006082P03LogUp - q11EdgeS004G006082P03LogDown) / q11EdgeS004G006082P03LogDown) = N3.frac (1) (790366274747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1909103351955557475765142992440824305788572660912331101521230242154058564455444299514160396476585996654348271653472524442726267551755483761128825768437390245888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15000097765365094452440409226320762402624499478596887226238237616924745863578490924754117400887461402284164991562998406335706387906650229551726488180579494789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15511997690517480184935026797468177241971413071593599927318114264685541191787432056293086173889770984599013418146616299600704121091391736 : Int) * 1909103351955557475765142992440824305788572660912331101521230242154058564455444299514160396476585996654348271653472524442726267551755483761128825768437390245888 - (235567512108732249000148567183193002573912588898901518410248347222468583463367015504241436427297838182045440262126045510646057272863199573588830751189 : Int) * 46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155) * (15000097765365094452440409226320762402624499478596887226238237616924745863578490924754117400887461402284164991562998406335706387906650229551726488180579494789120 : Int) = (-4951905904252165828138619887070029886762739049436789687928983572772970358382712555805673259306753979115332292091519212783617706410880039394017524266823493949029 : Int) * 46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155 * 1909103351955557475765142992440824305788572660912331101521230242154058564455444299514160396476585996654348271653472524442726267551755483761128825768437390245888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P03LogY) * q11EdgeS004G006082P03LogP6) / ((1 : Rat) - (q11EdgeS004G006082P03LogY ^ 2))))) = N3.frac (-4951905904252165828138619887070029886762739049436789687928983572772970358382712555805673259306753979115332292091519212783617706410880039394017524266823493949029) (15000097765365094452440409226320762402624499478596887226238237616924745863578490924754117400887461402284164991562998406335706387906650229551726488180579494789120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G006082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15000097765365094452440409226320762402624499478596887226238237616924745863578490924754117400887461402284164991562998406335706387906650229551726488180579494789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1430520798241147465938607142097545852911424587115944597839187394802546106679772465205585231865640773991028308063793030389376295843758604960606240099008512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4951905904252165828138619887070029886762739049436789687928983572772970358382712555805673259306753979115332292091519212783617706410880039394017524266823493949029 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15000097765365094452440409226320762402624499478596887226238237616924745863578490924754117400887461402284164991562998406335706387906650229551726488180579494789120) * (1430520798241147465938607142097545852911424587115944597839187394802546106679772465205585231865640773991028308063793030389376295843758604960606240099008512000000000000000000000 : Int) = (1510872368251851722829058057571101842200109056818279950540209543774384981485449782148670389535535261436294895517064668286228656761925830214457665820807614562076206447917811883 : Int) * 15000097765365094452440409226320762402624499478596887226238237616924745863578490924754117400887461402284164991562998406335706387906650229551726488180579494789120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P03LogY) * q11EdgeS004G006082P03LogP6) / ((1 : Rat) - (q11EdgeS004G006082P03LogY ^ 2))))) + ((q11EdgeS004G006082P03LogK : Rat) * L2.lo)) = N3.frac (1510872368251851722829058057571101842200109056818279950540209543774384981485449782148670389535535261436294895517064668286228656761925830214457665820807614562076206447917811883) (1430520798241147465938607142097545852911424587115944597839187394802546106679772465205585231865640773991028308063793030389376295843758604960606240099008512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1909103351955557475765142992440824305788572660912331101521230242154058564455444299514160396476585996654348271653472524442726267551755483761128825768437390245888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (105000684357555661167082864584245336818371496350178210583667663318473221045049436473278821806212229815989154940940988844349944715346551606862085417264056463523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15511997690517480184935026797468177241971413071593599927318114264685541191787432056293086173889770984599013418146616299600704121091391736 : Int) * 1909103351955557475765142992440824305788572660912331101521230242154058564455444299514160396476585996654348271653472524442726267551755483761128825768437390245888 + (235567512108732249000148567183193002573912588898901518410248347222468583463367015504241436427297838182045440262126045510646057272863199573588830751189 : Int) * 46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155) * (105000684357555661167082864584245336818371496350178210583667663318473221045049436473278821806212229815989154940940988844349944715346551606862085417264056463523840 : Int) = (-34663341303852734465009791819473866817187943062927143036623717984283474314207443709669341109680719846804563844615636060651458938705093975743170716772993075012413 : Int) * 46988268048681590505778846232870594275329690866686988385955718499469280054445467476193329196036550142909007368471204654437163459072822155 * 1909103351955557475765142992440824305788572660912331101521230242154058564455444299514160396476585996654348271653472524442726267551755483761128825768437390245888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P03LogY) * q11EdgeS004G006082P03LogP6) / ((1 : Rat) - (q11EdgeS004G006082P03LogY ^ 2))))) = N3.frac (-34663341303852734465009791819473866817187943062927143036623717984283474314207443709669341109680719846804563844615636060651458938705093975743170716772993075012413) (105000684357555661167082864584245336818371496350178210583667663318473221045049436473278821806212229815989154940940988844349944715346551606862085417264056463523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (105000684357555661167082864584245336818371496350178210583667663318473221045049436473278821806212229815989154940940988844349944715346551606862085417264056463523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790366274747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (105000684357555661167082864584245336818371496350178210583667663318473221045049436473278821806212229815989154940940988844349944715346551606862085417264056463523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34663341303852734465009791819473866817187943062927143036623717984283474314207443709669341109680719846804563844615636060651458938705093975743170716772993075012413 : Int) * 790366274747 + (1 : Int) * 105000684357555661167082864584245336818371496350178210583667663318473221045049436473278821806212229815989154940940988844349944715346551606862085417264056463523840) * (105000684357555661167082864584245336818371496350178210583667663318473221045049436473278821806212229815989154940940988844349944715346551606862085417264056463523840 : Int) = (-34663341303719883801067726630591123360843503984635860196705133693622705053960796870028503591781299462458375000645066931211447118118906976147759257061479973413693 : Int) * 105000684357555661167082864584245336818371496350178210583667663318473221045049436473278821806212229815989154940940988844349944715346551606862085417264056463523840 * 790366274747 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P03LogY) * q11EdgeS004G006082P03LogP6) / ((1 : Rat) - (q11EdgeS004G006082P03LogY ^ 2))))) + ((q11EdgeS004G006082P03LogUp - q11EdgeS004G006082P03LogDown) / q11EdgeS004G006082P03LogDown)) = N3.frac (-34663341303719883801067726630591123360843503984635860196705133693622705053960796870028503591781299462458375000645066931211447118118906976147759257061479973413693) (105000684357555661167082864584245336818371496350178210583667663318473221045049436473278821806212229815989154940940988844349944715346551606862085417264056463523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G006082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (105000684357555661167082864584245336818371496350178210583667663318473221045049436473278821806212229815989154940940988844349944715346551606862085417264056463523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10013645587688032261570249994682820970379972109811612184874311763617822746758407256439096623059485417937198156446551212725634070906310234724243680693059584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34663341303719883801067726630591123360843503984635860196705133693622705053960796870028503591781299462458375000645066931211447118118906976147759257061479973413693 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 105000684357555661167082864584245336818371496350178210583667663318473221045049436473278821806212229815989154940940988844349944715346551606862085417264056463523840) * (10013645587688032261570249994682820970379972109811612184874311763617822746758407256439096623059485417937198156446551212725634070906310234724243680693059584000000000000000000000 : Int) = (10576106580246833233291318957511090768709883107752808428923611420496207172404443330849728568257238085270234454434118664818657888043847563868133983606082835649136313295150646099 : Int) * 105000684357555661167082864584245336818371496350178210583667663318473221045049436473278821806212229815989154940940988844349944715346551606862085417264056463523840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P03LogY) * q11EdgeS004G006082P03LogP6) / ((1 : Rat) - (q11EdgeS004G006082P03LogY ^ 2))))) + ((q11EdgeS004G006082P03LogUp - q11EdgeS004G006082P03LogDown) / q11EdgeS004G006082P03LogDown)) + ((q11EdgeS004G006082P03LogK : Rat) * L2.hi)) = N3.frac (10576106580246833233291318957511090768709883107752808428923611420496207172404443330849728568257238085270234454434118664818657888043847563868133983606082835649136313295150646099) (10013645587688032261570249994682820970379972109811612184874311763617822746758407256439096623059485417937198156446551212725634070906310234724243680693059584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1430520798241147465938607142097545852911424587115944597839187394802546106679772465205585231865640773991028308063793030389376295843758604960606240099008512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1161270593912 : Int) * 1430520798241147465938607142097545852911424587115944597839187394802546106679772465205585231865640773991028308063793030389376295843758604960606240099008512000000000000000000000 ≤ (1510872368251851722829058057571101842200109056818279950540209543774384981485449782148670389535535261436294895517064668286228656761925830214457665820807614562076206447917811883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1407948527067498239148857327211573576854693513329428185687618612571831363474849444159482498261514431482187429131478990706886538714753512328735005500632205709140309341485662208 rfl
  have hInt115 : (1510872368251851722829058057571101842200109056818279950540209543774384981485449782148670389535535261436294895517064668286228656761925830214457665820807614562076206447917811883 : Int) * 1099511627776 < ((1161270593912 : Int)+1) * 1430520798241147465938607142097545852911424587115944597839187394802546106679772465205585231865640773991028308063793030389376295843758604960606240099008512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22572271173649226789749814885972276056731073786516412151568782230714743204923021046102733604126342508840878932314039682489757129005092631871234598376306290859690658514337791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P03LogY) * q11EdgeS004G006082P03LogP6) / ((1 : Rat) - (q11EdgeS004G006082P03LogY ^ 2))))) + ((q11EdgeS004G006082P03LogK : Rat) * L2.lo))) = N3.frac (1161270593912) 1099511627776 := root129_rdn_cert (1161270593912 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10013645587688032261570249994682820970379972109811612184874311763617822746758407256439096623059485417937198156446551212725634070906310234724243680693059584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1161270594186 : Int)-1) * 10013645587688032261570249994682820970379972109811612184874311763617822746758407256439096623059485417937198156446551212725634070906310234724243680693059584000000000000000000000 < (10576106580246833233291318957511090768709883107752808428923611420496207172404443330849728568257238085270234454434118664818657888043847563868133983606082835649136313295150646099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7175631398217708538714193792362206119317050779515101230884071380391377188486972607370166741183813685243999110776867436501895666494840627226721282386830399662597219449594445823 rfl
  have hInt119 : (10576106580246833233291318957511090768709883107752808428923611420496207172404443330849728568257238085270234454434118664818657888043847563868133983606082835649136313295150646099 : Int) * 1099511627776 ≤ (1161270594186 : Int) * 10013645587688032261570249994682820970379972109811612184874311763617822746758407256439096623059485417937198156446551212725634070906310234724243680693059584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2838014189470323722856056202320614851062921330296510953990240383226445558271434649068929881875671732693199045669683776223738404411469607497522398306229184337402780550405554176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P03LogY) * q11EdgeS004G006082P03LogP6) / ((1 : Rat) - (q11EdgeS004G006082P03LogY ^ 2))))) + ((q11EdgeS004G006082P03LogUp - q11EdgeS004G006082P03LogDown) / q11EdgeS004G006082P03LogDown)) + ((q11EdgeS004G006082P03LogK : Rat) * L2.hi))) = N3.frac (1161270594186) 1099511627776 := root129_rup_cert (1161270594186 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G006082P03LogPositive.lo = N3.frac (145158824239) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G006082P03LogPositive.hi = N3.frac (580635297093) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1161270593912 : Int) * 137438953472 = (145158824239 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P03LogY) * q11EdgeS004G006082P03LogP6) / ((1 : Rat) - (q11EdgeS004G006082P03LogY ^ 2))))) + ((q11EdgeS004G006082P03LogK : Rat) * L2.lo))) = q11EdgeS004G006082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1161270594186 : Int) * 549755813888 = (580635297093 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G006082P03LogY * q11EdgeS004G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P03LogY) * q11EdgeS004G006082P03LogP6) / ((1 : Rat) - (q11EdgeS004G006082P03LogY ^ 2))))) + ((q11EdgeS004G006082P03LogUp - q11EdgeS004G006082P03LogDown) / q11EdgeS004G006082P03LogDown)) + ((q11EdgeS004G006082P03LogK : Rat) * L2.hi))) = q11EdgeS004G006082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G006082P03LogValue : QI := ⟨((145158824239 : Rat) / 137438953472), ((580635297093 : Rat) / 549755813888)⟩
theorem q11EdgeS004G006082P03LogValue_exact : logI q11EdgeS004G006082P03LogArgument = q11EdgeS004G006082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082P03LogArgument q11EdgeS004G006082P03LogK q11EdgeS004G006082P03LogPositive q11EdgeS004G006082P03LogValue q11EdgeS004G006082P03LogK_exact q11EdgeS004G006082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P03LogArgument = N3.frac (331191530794207386307553364413054862372081) (115183602452394504275228611919609251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (115183602452394504275228611919609251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115183602452394504275228611919609251562499 rfl
  have hInt7 : (0 : Int) * 115183602452394504275228611919609251562500 < (331191530794207386307553364413054862372081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331191530794207386307553364413054862372080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P03LogPositive.lo = N3.frac (145158824239) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G006082P03LogPositive.hi = N3.frac (580635297093) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G006082P03LogValue.lo = N3.frac (145158824239) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G006082P03LogValue.hi = N3.frac (580635297093) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (145158824239 : Int) * 137438953472 = (145158824239 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G006082P03LogPositive.lo = q11EdgeS004G006082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (580635297093 : Int) * 549755813888 = (580635297093 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G006082P03LogPositive.hi = q11EdgeS004G006082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082P03AtanMagnitude : Rat := ((178614873814545274253 : Rat) / 69969892306250000000)
def q11EdgeS004G006082P03AtanReduced : Rat := ((69969892306250000000 : Rat) / 178614873814545274253)
def q11EdgeS004G006082P03AtanRatio : Rat := ((-38675089202045274253 : Rat) / 427199639935340548506)
def q11EdgeS004G006082P03AtanDown : Rat := ((-99540604223 : Rat) / 1099511627776)
def q11EdgeS004G006082P03AtanUp : Rat := ((-49770302111 : Rat) / 549755813888)
def q11EdgeS004G006082P03AtanIndex : Nat := 2
theorem q11EdgeS004G006082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082P03AtanArgument = q11EdgeS004G006082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082P03AtanArgument = N3.frac (178614873814545274253) (69969892306250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (69969892306250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69969892306249999999 rfl
  have hInt5 : (0 : Int) * 69969892306250000000 ≤ (178614873814545274253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178614873814545274253 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082P03AtanMagnitude = N3.frac (178614873814545274253) (69969892306250000000) := rfl
  have hInt8 : (69969892306250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69969892306250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (178614873814545274253 : Int) * 69969892306250000000 = (178614873814545274253 : Int) * 69969892306250000000 := rfl
  have hBridge11 : q11EdgeS004G006082P03AtanArgument = q11EdgeS004G006082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082P03AtanMagnitude = q11EdgeS004G006082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G006082P03AtanMagnitude = N3.frac (178614873814545274253) (69969892306250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (69969892306250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69969892306249999999 rfl
  have hInt5 : (1 : Int) * 69969892306250000000 < (178614873814545274253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108644981508295274252 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (69969892306250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (178614873814545274253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (178614873814545274253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 69969892306250000000 * (178614873814545274253 : Int) = (69969892306250000000 : Int) * 1 * (178614873814545274253 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082P03AtanMagnitude) = N3.frac (69969892306250000000) (178614873814545274253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082P03AtanReduced = N3.frac (69969892306250000000) (178614873814545274253) := rfl
  have hInt14 : (178614873814545274253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (178614873814545274253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (69969892306250000000 : Int) * 178614873814545274253 = (69969892306250000000 : Int) * 178614873814545274253 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082P03AtanMagnitude) = q11EdgeS004G006082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082P03AtanIndex_exact : atIdx q11EdgeS004G006082P03AtanReduced = q11EdgeS004G006082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G006082P03AtanReduced = N3.frac (69969892306250000000) (178614873814545274253) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (178614873814545274253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178614873814545274252 rfl
  have hInt12 : (1 : Int) * 178614873814545274253 ≤ (69969892306250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381144264635454725747 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (178614873814545274253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178614873814545274252 rfl
  have hInt24 : (3 : Int) * 178614873814545274253 ≤ (69969892306250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23914517006364177241 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (178614873814545274253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178614873814545274252 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (69969892306250000000 : Int) * 8 < (5 : Int) * 178614873814545274253 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333315230622726371264 rfl
  have hBridge37 : q11EdgeS004G006082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G006082P03AtanIndex]
theorem q11EdgeS004G006082P03AtanRatio_exact : (q11EdgeS004G006082P03AtanReduced - (q11EdgeS004G006082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082P03AtanReduced * ((q11EdgeS004G006082P03AtanIndex : Rat) / 4)) = q11EdgeS004G006082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G006082P03AtanReduced = N3.frac (69969892306250000000) (178614873814545274253) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G006082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G006082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G006082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (178614873814545274253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (357229747629090548506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((69969892306250000000 : Int) * 2 - (1 : Int) * 178614873814545274253) * (357229747629090548506 : Int) = (-38675089202045274253 : Int) * 178614873814545274253 * 2 := rfl
  have hBridge16 : (q11EdgeS004G006082P03AtanReduced - ((q11EdgeS004G006082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-38675089202045274253) (357229747629090548506) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (178614873814545274253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178614873814545274253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69969892306250000000 : Int) * (1 : Int) * (178614873814545274253 : Int) = (34984946153125000000 : Int) * 178614873814545274253 * 2 := rfl
  have hBridge22 : (q11EdgeS004G006082P03AtanReduced * ((q11EdgeS004G006082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (34984946153125000000) (178614873814545274253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (178614873814545274253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178614873814545274253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 178614873814545274253 + (34984946153125000000 : Int) * 1) * (178614873814545274253 : Int) = (213599819967670274253 : Int) * 1 * 178614873814545274253 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082P03AtanReduced * ((q11EdgeS004G006082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (213599819967670274253) (178614873814545274253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (357229747629090548506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (178614873814545274253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (427199639935340548506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213599819967670274253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-38675089202045274253 : Int) * 178614873814545274253 * (427199639935340548506 : Int) = (-38675089202045274253 : Int) * 357229747629090548506 * (213599819967670274253 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P03AtanReduced - ((q11EdgeS004G006082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P03AtanReduced * ((q11EdgeS004G006082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-38675089202045274253) (427199639935340548506) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082P03AtanRatio = N3.frac (-38675089202045274253) (427199639935340548506) := rfl
  have hInt35 : (427199639935340548506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (427199639935340548506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-38675089202045274253 : Int) * 427199639935340548506 = (-38675089202045274253 : Int) * 427199639935340548506 := rfl
  have hBridge38 : ((q11EdgeS004G006082P03AtanReduced - ((q11EdgeS004G006082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P03AtanReduced * ((q11EdgeS004G006082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082P03AtanDown_exact : rdn q11EdgeS004G006082P03AtanRatio = q11EdgeS004G006082P03AtanDown := by
  have hBridge1 : q11EdgeS004G006082P03AtanRatio = N3.frac (-38675089202045274253) (427199639935340548506) := rfl
  have hInt2 : 0 < (427199639935340548506 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-99540604223 : Int) * 427199639935340548506 ≤ (-38675089202045274253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89038407195107489510 rfl
  have hInt4 : (-38675089202045274253 : Int) * 1099511627776 < ((-99540604223 : Int)+1) * 427199639935340548506 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338161232740233058995 rfl
  have hBridge5 : (rdn q11EdgeS004G006082P03AtanRatio) = N3.frac (-99540604223) 1099511627776 := root129_rdn_cert (-99540604223 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99540604223 : Int) * 1099511627776 = (-99540604223 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082P03AtanRatio) = q11EdgeS004G006082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082P03AtanUp_exact : rup q11EdgeS004G006082P03AtanRatio = q11EdgeS004G006082P03AtanUp := by
  have hBridge1 : q11EdgeS004G006082P03AtanRatio = N3.frac (-38675089202045274253) (427199639935340548506) := rfl
  have hInt2 : 0 < (427199639935340548506 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-99540604222 : Int)-1) * 427199639935340548506 < (-38675089202045274253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89038407195107489509 rfl
  have hInt4 : (-38675089202045274253 : Int) * 1099511627776 ≤ (-99540604222 : Int) * 427199639935340548506 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338161232740233058996 rfl
  have hBridge5 : (rup q11EdgeS004G006082P03AtanRatio) = N3.frac (-99540604222) 1099511627776 := root129_rup_cert (-99540604222 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P03AtanUp = N3.frac (-49770302111) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99540604222 : Int) * 549755813888 = (-49770302111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082P03AtanRatio) = q11EdgeS004G006082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082P03AtanH0 : Rat := ((8923170837198497309373557838827742925837268208132248213773588246483914707609462637151461041533872939454044785818721596278853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G006082P03AtanH1 : Rat := ((2455003591416813163367770862220872171135997815639635932726700920054583331311085063427541330098918203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G006082P03AtanH2 : Rat := ((1217302287293284306050962650729440988862335995276781114637682213199231193413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G006082P03AtanH3 : Rat := ((143772507378079792745021217673706072291033889223999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G006082P03AtanH4 : Rat := ((13209009028759201592864375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G006082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P03AtanP1 : Rat := ((9908331889079925433729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G006082P03AtanP2 : Rat := ((98175040824158163768524801843118768770845441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G006082P03AtanP3 : Rat := ((972750887709729858366591831450075229772390262758638331081947279489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G006082P03AtanP4 : Rat := ((9638338640825122067839625230187065102214932377993742911777038546230823662876069910484481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G006082P03AtanP5 : Rat := ((95499858112638822653387908233782913996130771654954092924119699962672970041561399148451044895085007348448459649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G006082P03AtanP6 : Rat := ((946244289540067468016689622277092853048076097134529200303450145401808735646174448774811351072665478698194127925766342333648280101121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G006082P03AtanH6_exact : hsum (-q11EdgeS004G006082P03AtanDown ^ 2) 6 0 = q11EdgeS004G006082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge8 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (-9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082P03AtanH5_exact : hsum (-q11EdgeS004G006082P03AtanDown ^ 2) 5 1 = q11EdgeS004G006082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge8 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (-9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9908331889079925433729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH6)) = q11EdgeS004G006082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P03AtanDown ^ 2) 5 0 q11EdgeS004G006082P03AtanH6 q11EdgeS004G006082P03AtanH5 q11EdgeS004G006082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1d381fc27b22949f : q11EdgeS004G006082P03AtanH4 = N3.frac (13209009028759201592864375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanH4_exact : hsum (-q11EdgeS004G006082P03AtanDown ^ 2) 4 2 = q11EdgeS004G006082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge8 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (-9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P03AtanH4 = N3.frac (13209009028759201592864375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d381fc27b22949f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9908331889079925433729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9908331889079925433729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH5) = N3.frac (-9908331889079925433729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9908331889079925433729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13209009028759201592864375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH5)) = N3.frac (13209009028759201592864375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13209009028759201592864375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13209009028759201592864375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH5)) = q11EdgeS004G006082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P03AtanDown ^ 2) 4 1 q11EdgeS004G006082P03AtanH5 q11EdgeS004G006082P03AtanH4 q11EdgeS004G006082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_12919167ab8570a1 : q11EdgeS004G006082P03AtanH3 = N3.frac (143772507378079792745021217673706072291033889223999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanH3_exact : hsum (-q11EdgeS004G006082P03AtanDown ^ 2) 3 3 = q11EdgeS004G006082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge8 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (-9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P03AtanH3 = N3.frac (143772507378079792745021217673706072291033889223999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_12919167ab8570a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P03AtanH4 = N3.frac (13209009028759201592864375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d381fc27b22949f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9908331889079925433729 : Int) * (13209009028759201592864375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-130879245382799451020511537886563807843347504375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH4) = N3.frac (-130879245382799451020511537886563807843347504375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-130879245382799451020511537886563807843347504375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143772507378079792745021217673706072291033889223999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH4)) = N3.frac (143772507378079792745021217673706072291033889223999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143772507378079792745021217673706072291033889223999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143772507378079792745021217673706072291033889223999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH4)) = q11EdgeS004G006082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P03AtanDown ^ 2) 3 2 q11EdgeS004G006082P03AtanH4 q11EdgeS004G006082P03AtanH3 q11EdgeS004G006082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b44e6055df7ef8d : q11EdgeS004G006082P03AtanH2 = N3.frac (1217302287293284306050962650729440988862335995276781114637682213199231193413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanH2_exact : hsum (-q11EdgeS004G006082P03AtanDown ^ 2) 2 4 = q11EdgeS004G006082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge8 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (-9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P03AtanH2 = N3.frac (1217302287293284306050962650729440988862335995276781114637682213199231193413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b44e6055df7ef8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P03AtanH3 = N3.frac (143772507378079792745021217673706072291033889223999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_12919167ab8570a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9908331889079925433729 : Int) * (143772507378079792745021217673706072291033889223999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1424545719627206870052503457080308521222069051604564668118176859310862271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH3) = N3.frac (-1424545719627206870052503457080308521222069051604564668118176859310862271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1424545719627206870052503457080308521222069051604564668118176859310862271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217302287293284306050962650729440988862335995276781114637682213199231193413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH3)) = N3.frac (1217302287293284306050962650729440988862335995276781114637682213199231193413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217302287293284306050962650729440988862335995276781114637682213199231193413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217302287293284306050962650729440988862335995276781114637682213199231193413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH3)) = q11EdgeS004G006082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P03AtanDown ^ 2) 2 3 q11EdgeS004G006082P03AtanH3 q11EdgeS004G006082P03AtanH2 q11EdgeS004G006082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a8eb20c12d0c845 : q11EdgeS004G006082P03AtanH1 = N3.frac (2455003591416813163367770862220872171135997815639635932726700920054583331311085063427541330098918203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanH1_exact : hsum (-q11EdgeS004G006082P03AtanDown ^ 2) 1 5 = q11EdgeS004G006082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge8 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (-9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P03AtanH1 = N3.frac (2455003591416813163367770862220872171135997815639635932726700920054583331311085063427541330098918203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a8eb20c12d0c845
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P03AtanH2 = N3.frac (1217302287293284306050962650729440988862335995276781114637682213199231193413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b44e6055df7ef8d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9908331889079925433729 : Int) * (1217302287293284306050962650729440988862335995276781114637682213199231193413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12061435071837981798479208404960521230125907682298016562132136980080451965554771848979880312827077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH2) = N3.frac (-12061435071837981798479208404960521230125907682298016562132136980080451965554771848979880312827077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12061435071837981798479208404960521230125907682298016562132136980080451965554771848979880312827077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455003591416813163367770862220872171135997815639635932726700920054583331311085063427541330098918203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH2)) = N3.frac (2455003591416813163367770862220872171135997815639635932726700920054583331311085063427541330098918203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455003591416813163367770862220872171135997815639635932726700920054583331311085063427541330098918203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455003591416813163367770862220872171135997815639635932726700920054583331311085063427541330098918203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH2)) = q11EdgeS004G006082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P03AtanDown ^ 2) 1 4 q11EdgeS004G006082P03AtanH2 q11EdgeS004G006082P03AtanH1 q11EdgeS004G006082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0b8066a665df94c7 : q11EdgeS004G006082P03AtanH0 = N3.frac (8923170837198497309373557838827742925837268208132248213773588246483914707609462637151461041533872939454044785818721596278853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanH0_exact : hsum (-q11EdgeS004G006082P03AtanDown ^ 2) 0 6 = q11EdgeS004G006082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge8 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (-9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P03AtanH0 = N3.frac (8923170837198497309373557838827742925837268208132248213773588246483914707609462637151461041533872939454044785818721596278853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b8066a665df94c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P03AtanH1 = N3.frac (2455003591416813163367770862220872171135997815639635932726700920054583331311085063427541330098918203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a8eb20c12d0c845
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9908331889079925433729 : Int) * (2455003591416813163367770862220872171135997815639635932726700920054583331311085063427541330098918203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-24324990372640953784202092162693218715162364021011258184646423929429302678892102240260107581804646471359705066848468268987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH1) = N3.frac (-24324990372640953784202092162693218715162364021011258184646423929429302678892102240260107581804646471359705066848468268987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-24324990372640953784202092162693218715162364021011258184646423929429302678892102240260107581804646471359705066848468268987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923170837198497309373557838827742925837268208132248213773588246483914707609462637151461041533872939454044785818721596278853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH1)) = N3.frac (8923170837198497309373557838827742925837268208132248213773588246483914707609462637151461041533872939454044785818721596278853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923170837198497309373557838827742925837268208132248213773588246483914707609462637151461041533872939454044785818721596278853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923170837198497309373557838827742925837268208132248213773588246483914707609462637151461041533872939454044785818721596278853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P03AtanDown ^ 2)) * q11EdgeS004G006082P03AtanH1)) = q11EdgeS004G006082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P03AtanDown ^ 2) 0 5 q11EdgeS004G006082P03AtanH1 q11EdgeS004G006082P03AtanH0 q11EdgeS004G006082P03AtanH1_exact hBridge33
theorem q11EdgeS004G006082P03AtanP0_exact : (q11EdgeS004G006082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G006082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_53fefba1642fa2f7 : q11EdgeS004G006082P03AtanP1 = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanP1_exact : (q11EdgeS004G006082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G006082P03AtanP1 = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_53fefba1642fa2f7
  have hBridge2 : q11EdgeS004G006082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge10 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9908331889079925433729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P03AtanP0 * (q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9908331889079925433729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9908331889079925433729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P03AtanP0 * (q11EdgeS004G006082P03AtanDown ^ 2)) = q11EdgeS004G006082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P03AtanDown ^ 2) 0 q11EdgeS004G006082P03AtanP0 q11EdgeS004G006082P03AtanP1 q11EdgeS004G006082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee4e9cfd54a1028e : q11EdgeS004G006082P03AtanP2 = N3.frac (98175040824158163768524801843118768770845441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanP2_exact : (q11EdgeS004G006082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G006082P03AtanP2 = N3.frac (98175040824158163768524801843118768770845441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee4e9cfd54a1028e
  have hBridge2 : q11EdgeS004G006082P03AtanP1 = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_53fefba1642fa2f7
  have hBridge3 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge10 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9908331889079925433729 : Int) * (9908331889079925433729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (98175040824158163768524801843118768770845441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P03AtanP1 * (q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (98175040824158163768524801843118768770845441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98175040824158163768524801843118768770845441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (98175040824158163768524801843118768770845441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P03AtanP1 * (q11EdgeS004G006082P03AtanDown ^ 2)) = q11EdgeS004G006082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P03AtanDown ^ 2) 1 q11EdgeS004G006082P03AtanP1 q11EdgeS004G006082P03AtanP2 q11EdgeS004G006082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c938c8420c35da80 : q11EdgeS004G006082P03AtanP3 = N3.frac (972750887709729858366591831450075229772390262758638331081947279489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanP3_exact : (q11EdgeS004G006082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G006082P03AtanP3 = N3.frac (972750887709729858366591831450075229772390262758638331081947279489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c938c8420c35da80
  have hBridge2 : q11EdgeS004G006082P03AtanP2 = N3.frac (98175040824158163768524801843118768770845441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee4e9cfd54a1028e
  have hBridge3 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge10 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98175040824158163768524801843118768770845441 : Int) * (9908331889079925433729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (972750887709729858366591831450075229772390262758638331081947279489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P03AtanP2 * (q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (972750887709729858366591831450075229772390262758638331081947279489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (972750887709729858366591831450075229772390262758638331081947279489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (972750887709729858366591831450075229772390262758638331081947279489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P03AtanP2 * (q11EdgeS004G006082P03AtanDown ^ 2)) = q11EdgeS004G006082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P03AtanDown ^ 2) 2 q11EdgeS004G006082P03AtanP2 q11EdgeS004G006082P03AtanP3 q11EdgeS004G006082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_53318279dd3f06ca : q11EdgeS004G006082P03AtanP4 = N3.frac (9638338640825122067839625230187065102214932377993742911777038546230823662876069910484481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanP4_exact : (q11EdgeS004G006082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G006082P03AtanP4 = N3.frac (9638338640825122067839625230187065102214932377993742911777038546230823662876069910484481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53318279dd3f06ca
  have hBridge2 : q11EdgeS004G006082P03AtanP3 = N3.frac (972750887709729858366591831450075229772390262758638331081947279489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c938c8420c35da80
  have hBridge3 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge10 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (972750887709729858366591831450075229772390262758638331081947279489 : Int) * (9908331889079925433729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9638338640825122067839625230187065102214932377993742911777038546230823662876069910484481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P03AtanP3 * (q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (9638338640825122067839625230187065102214932377993742911777038546230823662876069910484481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9638338640825122067839625230187065102214932377993742911777038546230823662876069910484481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9638338640825122067839625230187065102214932377993742911777038546230823662876069910484481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P03AtanP3 * (q11EdgeS004G006082P03AtanDown ^ 2)) = q11EdgeS004G006082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P03AtanDown ^ 2) 3 q11EdgeS004G006082P03AtanP3 q11EdgeS004G006082P03AtanP4 q11EdgeS004G006082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_64bc833385698987 : q11EdgeS004G006082P03AtanP5 = N3.frac (95499858112638822653387908233782913996130771654954092924119699962672970041561399148451044895085007348448459649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanP5_exact : (q11EdgeS004G006082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G006082P03AtanP5 = N3.frac (95499858112638822653387908233782913996130771654954092924119699962672970041561399148451044895085007348448459649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64bc833385698987
  have hBridge2 : q11EdgeS004G006082P03AtanP4 = N3.frac (9638338640825122067839625230187065102214932377993742911777038546230823662876069910484481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53318279dd3f06ca
  have hBridge3 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge10 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9638338640825122067839625230187065102214932377993742911777038546230823662876069910484481 : Int) * (9908331889079925433729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (95499858112638822653387908233782913996130771654954092924119699962672970041561399148451044895085007348448459649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P03AtanP4 * (q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (95499858112638822653387908233782913996130771654954092924119699962672970041561399148451044895085007348448459649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95499858112638822653387908233782913996130771654954092924119699962672970041561399148451044895085007348448459649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (95499858112638822653387908233782913996130771654954092924119699962672970041561399148451044895085007348448459649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P03AtanP4 * (q11EdgeS004G006082P03AtanDown ^ 2)) = q11EdgeS004G006082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P03AtanDown ^ 2) 4 q11EdgeS004G006082P03AtanP4 q11EdgeS004G006082P03AtanP5 q11EdgeS004G006082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_77c4314f5b41f4a1 : q11EdgeS004G006082P03AtanP6 = N3.frac (946244289540067468016689622277092853048076097134529200303450145401808735646174448774811351072665478698194127925766342333648280101121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanP6_exact : (q11EdgeS004G006082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G006082P03AtanP6 = N3.frac (946244289540067468016689622277092853048076097134529200303450145401808735646174448774811351072665478698194127925766342333648280101121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_77c4314f5b41f4a1
  have hBridge2 : q11EdgeS004G006082P03AtanP5 = N3.frac (95499858112638822653387908233782913996130771654954092924119699962672970041561399148451044895085007348448459649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64bc833385698987
  have hBridge3 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-99540604223 : Int) * (-99540604223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9908331889079925433729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P03AtanDown ^ 2) = (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanDown) := pow_two q11EdgeS004G006082P03AtanDown
  have hBridge10 : (q11EdgeS004G006082P03AtanDown ^ 2) = N3.frac (9908331889079925433729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95499858112638822653387908233782913996130771654954092924119699962672970041561399148451044895085007348448459649 : Int) * (9908331889079925433729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (946244289540067468016689622277092853048076097134529200303450145401808735646174448774811351072665478698194127925766342333648280101121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P03AtanP5 * (q11EdgeS004G006082P03AtanDown ^ 2)) = N3.frac (946244289540067468016689622277092853048076097134529200303450145401808735646174448774811351072665478698194127925766342333648280101121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (946244289540067468016689622277092853048076097134529200303450145401808735646174448774811351072665478698194127925766342333648280101121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (946244289540067468016689622277092853048076097134529200303450145401808735646174448774811351072665478698194127925766342333648280101121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P03AtanP5 * (q11EdgeS004G006082P03AtanDown ^ 2)) = q11EdgeS004G006082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P03AtanDown ^ 2) 5 q11EdgeS004G006082P03AtanP5 q11EdgeS004G006082P03AtanP6 q11EdgeS004G006082P03AtanP5_exact hBridge19
def q11EdgeS004G006082P03AtanSeries : QI := ⟨((-13959262876966096856414899985560814221132233021988198303344429149400138020260723464504326666119919910508423427764841393924078617934945849299734974466323610282167 : Rat) / (45045 * 2 ^ 520)), ((-13959262876824824958148635080493705624519923317582143436545188693008369437026994361529813655572622026916164550064510601383572774924535373700561387454775905802057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G006082P03AtanShifted : QI := ⟨((5505219379651803266793160840345933460712451291349046622449554660065434296608629165876722999503786193354753496772138267155231143519920221515707099487705694534423767175325694713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1101043875933055200981711035225547323206294685705748456141506835656489839731668763515806701014942030083803734846506976298534746449645304969498740053376697275384103001566501531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G006082P03AtanPositive : QI := ⟨((3531230719759044185012882690347532368179591877080636855436049629678033591105271567005914488525035440213531630353063642583511096642301114111922014342346291553312880944862700901 : Rat) / (859165191650390625 * 2 ^ 520)), ((17656153598808693663253532727485805851484353587529679537344026987089187784297209916569828121625625440794281779880125003634428917283074845590701768151463953374104744319452038407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G006082P03AtanValue : QI := ⟨((1316592878375 : Rat) / 1099511627776), ((1316592878377 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1893421630a4d03d : q11EdgeS004G006082P03AtanSeries.lo = N3.frac (-13959262876966096856414899985560814221132233021988198303344429149400138020260723464504326666119919910508423427764841393924078617934945849299734974466323610282167) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_320309ee2baedc6a : q11EdgeS004G006082P03AtanSeries.hi = N3.frac (-13959262876824824958148635080493705624519923317582143436545188693008369437026994361529813655572622026916164550064510601383572774924535373700561387454775905802057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanSeries_exact : atser q11EdgeS004G006082P03AtanRatio = q11EdgeS004G006082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082P03AtanRatio q11EdgeS004G006082P03AtanDown q11EdgeS004G006082P03AtanUp q11EdgeS004G006082P03AtanH0 q11EdgeS004G006082P03AtanP6 q11EdgeS004G006082P03AtanSeries
    q11EdgeS004G006082P03AtanDown_exact q11EdgeS004G006082P03AtanUp_exact q11EdgeS004G006082P03AtanH0_exact q11EdgeS004G006082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P03AtanDown = N3.frac (-99540604223) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P03AtanUp = N3.frac (-49770302111) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G006082P03AtanH0 = N3.frac (8923170837198497309373557838827742925837268208132248213773588246483914707609462637151461041533872939454044785818721596278853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b8066a665df94c7
  have hBridge7 : q11EdgeS004G006082P03AtanP6 = N3.frac (946244289540067468016689622277092853048076097134529200303450145401808735646174448774811351072665478698194127925766342333648280101121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_77c4314f5b41f4a1
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-99540604223 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99540604222 rfl
  have hBridge11 : q11EdgeS004G006082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-99540604223 : Int) * (8923170837198497309373557838827742925837268208132248213773588246483914707609462637151461041533872939454044785818721596278853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-888217816719791186762683708896151580853155555609192509490435444973819925245842286814399439641526611114564713721698169439016096017396219 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanH0) = N3.frac (-888217816719791186762683708896151580853155555609192509490435444973819925245842286814399439641526611114564713721698169439016096017396219) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G006082P03AtanDown) = N3.frac (99540604223) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-99540604223) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (99540604223 : Int) * (946244289540067468016689622277092853048076097134529200303450145401808735646174448774811351072665478698194127925766342333648280101121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (94189728323381674534567012449715463724280441976454675514842422424853246663299882969508683948612100928771778952681339406208013665230331879633983 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G006082P03AtanDown) * q11EdgeS004G006082P03AtanP6) = N3.frac (94189728323381674534567012449715463724280441976454675514842422424853246663299882969508683948612100928771778952681339406208013665230331879633983) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (94189728323381674534567012449715463724280441976454675514842422424853246663299882969508683948612100928771778952681339406208013665230331879633983 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (94189728323381674534567012449715463724280441976454675514842422424853246663299882969508683948612100928771778952681339406208013665230331879633983 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G006082P03AtanDown) * q11EdgeS004G006082P03AtanP6) / (13 : Rat)) = N3.frac (94189728323381674534567012449715463724280441976454675514842422424853246663299882969508683948612100928771778952681339406208013665230331879633983) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-888217816719791186762683708896151580853155555609192509490435444973819925245842286814399439641526611114564713721698169439016096017396219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (94189728323381674534567012449715463724280441976454675514842422424853246663299882969508683948612100928771778952681339406208013665230331879633983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13959262876966096856414899985560814221132233021988198303344429149400138020260723464504326666119919910508423427764841393924078617934945849299734974466323610282167 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanH0) - (((-q11EdgeS004G006082P03AtanDown) * q11EdgeS004G006082P03AtanP6) / (13 : Rat))) = N3.frac (-13959262876966096856414899985560814221132233021988198303344429149400138020260723464504326666119919910508423427764841393924078617934945849299734974466323610282167) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-888217816719791186762683708896151580853155555609192509490435444973819925245842286814399439641526611114564713721698169439016096017396219 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (94189728323381674534567012449715463724280441976454675514842422424853246663299882969508683948612100928771778952681339406208013665230331879633983 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13959262876965444121597618950556289671735956493824589039881532318498820162273319231504949997930941215328659545905405005495936536252860827765034928266397746779977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanH0) + (((-q11EdgeS004G006082P03AtanDown) * q11EdgeS004G006082P03AtanP6) / (13 : Rat))) = N3.frac (-13959262876965444121597618950556289671735956493824589039881532318498820162273319231504949997930941215328659545905405005495936536252860827765034928266397746779977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-49770302111 : Int) * 1099511627776 - (-99540604223 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G006082P03AtanUp - q11EdgeS004G006082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13959262876965444121597618950556289671735956493824589039881532318498820162273319231504949997930941215328659545905405005495936536252860827765034928266397746779977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13959262876824824958148635080493705624519923317582143436545188693008369437026994361529813655572622026916164550064510601383572774924535373700561387454775905802057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanH0) + (((-q11EdgeS004G006082P03AtanDown) * q11EdgeS004G006082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P03AtanUp - q11EdgeS004G006082P03AtanDown)) = N3.frac (-13959262876824824958148635080493705624519923317582143436545188693008369437026994361529813655572622026916164550064510601383572774924535373700561387454775905802057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G006082P03AtanSeries.lo = N3.frac (-13959262876966096856414899985560814221132233021988198303344429149400138020260723464504326666119919910508423427764841393924078617934945849299734974466323610282167) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1893421630a4d03d
  have hBridge53 : q11EdgeS004G006082P03AtanSeries.hi = N3.frac (-13959262876824824958148635080493705624519923317582143436545188693008369437026994361529813655572622026916164550064510601383572774924535373700561387454775905802057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_320309ee2baedc6a
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13959262876966096856414899985560814221132233021988198303344429149400138020260723464504326666119919910508423427764841393924078617934945849299734974466323610282167 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13959262876966096856414899985560814221132233021988198303344429149400138020260723464504326666119919910508423427764841393924078617934945849299734974466323610282167 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanH0) - (((-q11EdgeS004G006082P03AtanDown) * q11EdgeS004G006082P03AtanP6) / (13 : Rat))) = q11EdgeS004G006082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13959262876824824958148635080493705624519923317582143436545188693008369437026994361529813655572622026916164550064510601383572774924535373700561387454775905802057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13959262876824824958148635080493705624519923317582143436545188693008369437026994361529813655572622026916164550064510601383572774924535373700561387454775905802057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G006082P03AtanDown * q11EdgeS004G006082P03AtanH0) + (((-q11EdgeS004G006082P03AtanDown) * q11EdgeS004G006082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P03AtanUp - q11EdgeS004G006082P03AtanDown)) = q11EdgeS004G006082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e834a33b230b33be : q11EdgeS004G006082P03AtanShifted.lo = N3.frac (5505219379651803266793160840345933460712451291349046622449554660065434296608629165876722999503786193354753496772138267155231143519920221515707099487705694534423767175325694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf9e6a6be54964c1 : q11EdgeS004G006082P03AtanShifted.hi = N3.frac (1101043875933055200981711035225547323206294685705748456141506835656489839731668763515806701014942030083803734846506976298534746449645304969498740053376697275384103001566501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanShifted_exact : atanS q11EdgeS004G006082P03AtanReduced = q11EdgeS004G006082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082P03AtanReduced q11EdgeS004G006082P03AtanRatio q11EdgeS004G006082P03AtanIndex q11EdgeS004G006082P03AtanSeries q11EdgeS004G006082P03AtanShifted
    q11EdgeS004G006082P03AtanIndex_exact q11EdgeS004G006082P03AtanRatio_exact q11EdgeS004G006082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082P03AtanSeries.lo = N3.frac (-13959262876966096856414899985560814221132233021988198303344429149400138020260723464504326666119919910508423427764841393924078617934945849299734974466323610282167) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1893421630a4d03d
  have hBridge9 : q11EdgeS004G006082P03AtanSeries.hi = N3.frac (-13959262876824824958148635080493705624519923317582143436545188693008369437026994361529813655572622026916164550064510601383572774924535373700561387454775905802057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_320309ee2baedc6a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13959262876966096856414899985560814221132233021988198303344429149400138020260723464504326666119919910508423427764841393924078617934945849299734974466323610282167 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5505219379651803266793160840345933460712451291349046622449554660065434296608629165876722999503786193354753496772138267155231143519920221515707099487705694534423767175325694713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G006082P03AtanSeries.lo) = N3.frac (5505219379651803266793160840345933460712451291349046622449554660065434296608629165876722999503786193354753496772138267155231143519920221515707099487705694534423767175325694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13959262876824824958148635080493705624519923317582143436545188693008369437026994361529813655572622026916164550064510601383572774924535373700561387454775905802057 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1101043875933055200981711035225547323206294685705748456141506835656489839731668763515806701014942030083803734846506976298534746449645304969498740053376697275384103001566501531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G006082P03AtanSeries.hi) = N3.frac (1101043875933055200981711035225547323206294685705748456141506835656489839731668763515806701014942030083803734846506976298534746449645304969498740053376697275384103001566501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082P03AtanShifted.lo = N3.frac (5505219379651803266793160840345933460712451291349046622449554660065434296608629165876722999503786193354753496772138267155231143519920221515707099487705694534423767175325694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e834a33b230b33be
  have hBridge21 : q11EdgeS004G006082P03AtanShifted.hi = N3.frac (1101043875933055200981711035225547323206294685705748456141506835656489839731668763515806701014942030083803734846506976298534746449645304969498740053376697275384103001566501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf9e6a6be54964c1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5505219379651803266793160840345933460712451291349046622449554660065434296608629165876722999503786193354753496772138267155231143519920221515707099487705694534423767175325694713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5505219379651803266793160840345933460712451291349046622449554660065434296608629165876722999503786193354753496772138267155231143519920221515707099487705694534423767175325694713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G006082P03AtanSeries.lo) = q11EdgeS004G006082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1101043875933055200981711035225547323206294685705748456141506835656489839731668763515806701014942030083803734846506976298534746449645304969498740053376697275384103001566501531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1101043875933055200981711035225547323206294685705748456141506835656489839731668763515806701014942030083803734846506976298534746449645304969498740053376697275384103001566501531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G006082P03AtanSeries.hi) = q11EdgeS004G006082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_31264057fdef0fb5 : q11EdgeS004G006082P03AtanPositive.lo = N3.frac (3531230719759044185012882690347532368179591877080636855436049629678033591105271567005914488525035440213531630353063642583511096642301114111922014342346291553312880944862700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7f8325a9a297dd5 : q11EdgeS004G006082P03AtanPositive.hi = N3.frac (17656153598808693663253532727485805851484353587529679537344026987089187784297209916569828121625625440794281779880125003634428917283074845590701768151463953374104744319452038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P03AtanPositive_exact : atanP q11EdgeS004G006082P03AtanMagnitude = q11EdgeS004G006082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082P03AtanMagnitude q11EdgeS004G006082P03AtanReduced q11EdgeS004G006082P03AtanShifted q11EdgeS004G006082P03AtanPositive
    q11EdgeS004G006082P03AtanReduced_exact q11EdgeS004G006082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P03AtanMagnitude = N3.frac (178614873814545274253) (69969892306250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (69969892306250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69969892306249999999 rfl
  have hInt7 : (1 : Int) * 69969892306250000000 < (178614873814545274253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108644981508295274252 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082P03AtanShifted.lo = N3.frac (5505219379651803266793160840345933460712451291349046622449554660065434296608629165876722999503786193354753496772138267155231143519920221515707099487705694534423767175325694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e834a33b230b33be
  have hBridge24 : q11EdgeS004G006082P03AtanShifted.hi = N3.frac (1101043875933055200981711035225547323206294685705748456141506835656489839731668763515806701014942030083803734846506976298534746449645304969498740053376697275384103001566501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf9e6a6be54964c1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1101043875933055200981711035225547323206294685705748456141506835656489839731668763515806701014942030083803734846506976298534746449645304969498740053376697275384103001566501531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3531230719759044185012882690347532368179591877080636855436049629678033591105271567005914488525035440213531630353063642583511096642301114111922014342346291553312880944862700901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P03AtanShifted.hi) = N3.frac (3531230719759044185012882690347532368179591877080636855436049629678033591105271567005914488525035440213531630353063642583511096642301114111922014342346291553312880944862700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5505219379651803266793160840345933460712451291349046622449554660065434296608629165876722999503786193354753496772138267155231143519920221515707099487705694534423767175325694713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17656153598808693663253532727485805851484353587529679537344026987089187784297209916569828121625625440794281779880125003634428917283074845590701768151463953374104744319452038407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P03AtanShifted.lo) = N3.frac (17656153598808693663253532727485805851484353587529679537344026987089187784297209916569828121625625440794281779880125003634428917283074845590701768151463953374104744319452038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082P03AtanPositive.lo = N3.frac (3531230719759044185012882690347532368179591877080636855436049629678033591105271567005914488525035440213531630353063642583511096642301114111922014342346291553312880944862700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31264057fdef0fb5
  have hBridge46 : q11EdgeS004G006082P03AtanPositive.hi = N3.frac (17656153598808693663253532727485805851484353587529679537344026987089187784297209916569828121625625440794281779880125003634428917283074845590701768151463953374104744319452038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7f8325a9a297dd5
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3531230719759044185012882690347532368179591877080636855436049629678033591105271567005914488525035440213531630353063642583511096642301114111922014342346291553312880944862700901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3531230719759044185012882690347532368179591877080636855436049629678033591105271567005914488525035440213531630353063642583511096642301114111922014342346291553312880944862700901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P03AtanShifted.hi) = q11EdgeS004G006082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17656153598808693663253532727485805851484353587529679537344026987089187784297209916569828121625625440794281779880125003634428917283074845590701768151463953374104744319452038407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17656153598808693663253532727485805851484353587529679537344026987089187784297209916569828121625625440794281779880125003634428917283074845590701768151463953374104744319452038407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P03AtanShifted.lo) = q11EdgeS004G006082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082P03AtanValue_exact : atanI q11EdgeS004G006082P03AtanArgument = q11EdgeS004G006082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082P03AtanArgument q11EdgeS004G006082P03AtanMagnitude q11EdgeS004G006082P03AtanPositive q11EdgeS004G006082P03AtanValue
    q11EdgeS004G006082P03AtanMagnitude_exact q11EdgeS004G006082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P03AtanArgument = N3.frac (178614873814545274253) (69969892306250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (69969892306250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69969892306249999999 rfl
  have hInt7 : (0 : Int) * 69969892306250000000 ≤ (178614873814545274253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178614873814545274253 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P03AtanPositive.lo = N3.frac (3531230719759044185012882690347532368179591877080636855436049629678033591105271567005914488525035440213531630353063642583511096642301114111922014342346291553312880944862700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31264057fdef0fb5
  have hBridge10 : q11EdgeS004G006082P03AtanPositive.hi = N3.frac (17656153598808693663253532727485805851484353587529679537344026987089187784297209916569828121625625440794281779880125003634428917283074845590701768151463953374104744319452038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7f8325a9a297dd5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1316592878375 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3531230719759044185012882690347532368179591877080636855436049629678033591105271567005914488525035440213531630353063642583511096642301114111922014342346291553312880944862700901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2531468248275261979176312583572692331399981222697734426822885306326114917538461373812329905817179321317702279749720565157770828970011193052498600611395613114081172486331826176 rfl
  have hInt13 : (3531230719759044185012882690347532368179591877080636855436049629678033591105271567005914488525035440213531630353063642583511096642301114111922014342346291553312880944862700901 : Int) * 1099511627776 < ((1316592878375 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 417529350378372231518570014299291744831991596582462642022611887191692019642509932682008120359227733859531533980798302814432997452176957549245069893873225285918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G006082P03AtanPositive.lo) = N3.frac (1316592878375) 1099511627776 := root129_rdn_cert (1316592878375 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1316592878377 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17656153598808693663253532727485805851484353587529679537344026987089187784297209916569828121625625440794281779880125003634428917283074845590701768151463953374104744319452038407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12725785545026552252067171219214806734351606177712766083109174631581909378631853225600944093657675923716434998944083931329987884922979375021314777980082721405000089241839992831 rfl
  have hInt17 : (17656153598808693663253532727485805851484353587529679537344026987089187784297209916569828121625625440794281779880125003634428917283074845590701768151463953374104744319452038407 : Int) * 1099511627776 ≤ (1316592878377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2019202448241618801407241770145113646808257918688219261118311336007125307273003306870746037224359352169734069708510408531031247187961377987403574546261470594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G006082P03AtanPositive.hi) = N3.frac (1316592878377) 1099511627776 := root129_rup_cert (1316592878377 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082P03AtanValue.lo = N3.frac (1316592878375) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G006082P03AtanValue.hi = N3.frac (1316592878377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1316592878375 : Int) * 1099511627776 = (1316592878375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082P03AtanPositive.lo) = q11EdgeS004G006082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1316592878377 : Int) * 1099511627776 = (1316592878377 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082P03AtanPositive.hi) = q11EdgeS004G006082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082P03 : EV := ⟨⟨((-1231267585 : Rat) / 274877906944), ((-4925070121 : Rat) / 1099511627776)⟩, ⟨((145158824239 : Rat) / 274877906944), ((580635297093 : Rat) / 1099511627776)⟩, ⟨((1316592878375 : Rat) / 1099511627776), ((1316592878377 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G006082P03AtU_exact : edge q11EdgeS004G006082P03U q11EdgeS004G006082Y = q11EdgeS004G006082P03 := by
  refine q11Edge082_exact q11EdgeS004G006082P03U q11EdgeS004G006082Y q11EdgeS004G006082P03LogArgument q11EdgeS004G006082P03AtanArgument q11EdgeS004G006082P03LogValue q11EdgeS004G006082P03AtanValue q11EdgeS004G006082P03
    q11EdgeS004G006082P03LogArgument_exact q11EdgeS004G006082P03AtanArgument_exact q11EdgeS004G006082P03LogValue_exact q11EdgeS004G006082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P03U = N3.frac (535844621443635822759) (339387098240923861250) := rfl
  have hBridge5 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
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
  have hInt17 : 0 < (339387098240923861250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339387098240923861249 rfl
  have hInt18 : (0 : Int) * 339387098240923861250 ≤ (535844621443635822759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535844621443635822759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082P03LogValue.lo = N3.frac (145158824239) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G006082P03LogValue.hi = N3.frac (580635297093) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (145158824239 : Int) * (274877906944 : Int) = (145158824239 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.lo) = N3.frac (145158824239) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (580635297093 : Int) * (1099511627776 : Int) = (580635297093 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.hi) = N3.frac (580635297093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082P03AtanValue.lo = N3.frac (1316592878375) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G006082P03AtanValue.hi = N3.frac (1316592878377) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((145158824239 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-129719082705 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.lo) - (1 : Rat)) = N3.frac (-129719082705) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (339387098240923861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (18658003041652571045053333504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (535844621443635822759 : Int) * (-129719082705 : Int) * (18658003041652571045053333504000 : Int) = (-13901854553215282357675088456619 : Int) * 339387098240923861250 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.lo) - (1 : Rat))) = N3.frac (-13901854553215282357675088456619) (18658003041652571045053333504000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (1316592878375 : Int) * (4664500760413142761263333376 : Int) = (3454569821665292043837890625 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082P03AtanValue.lo) = N3.frac (3454569821665292043837890625) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18658003041652571045053333504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (18658003041652571045053333504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13901854553215282357675088456619 : Int) * 4664500760413142761263333376 + (3454569821665292043837890625 : Int) * 18658003041652571045053333504000) * (18658003041652571045053333504000 : Int) = (-83575266554114182323525956619 : Int) * 18658003041652571045053333504000 * 4664500760413142761263333376 := rfl
  have hBridge57 : ((q11EdgeS004G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P03AtanValue.lo)) = N3.frac (-83575266554114182323525956619) (18658003041652571045053333504000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((580635297093 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-518876330683 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.hi) - (1 : Rat)) = N3.frac (-518876330683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (339387098240923861250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (373160060833051420901066670080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (535844621443635822759 : Int) * (-518876330683 : Int) * (373160060833051420901066670080000 : Int) = (-278037090990894934015723661414397 : Int) * 339387098240923861250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.hi) - (1 : Rat))) = N3.frac (-278037090990894934015723661414397) (373160060833051420901066670080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (1316592878377 : Int) * (4664500760413142761263333376 : Int) = (3454569821670539785760859375 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082P03AtanValue.hi) = N3.frac (3454569821670539785760859375) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (373160060833051420901066670080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (373160060833051420901066670080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-278037090990894934015723661414397 : Int) * 4664500760413142761263333376 + (3454569821670539785760859375 : Int) * 373160060833051420901066670080000) * (373160060833051420901066670080000 : Int) = (-1671505257251751154854911414397 : Int) * 373160060833051420901066670080000 * 4664500760413142761263333376 := rfl
  have hBridge77 : ((q11EdgeS004G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P03AtanValue.hi)) = N3.frac (-1671505257251751154854911414397) (373160060833051420901066670080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18658003041652571045053333504000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-4925070340 : Int) * 18658003041652571045053333504000 ≤ (-83575266554114182323525956619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13345687242427706136734419910656 rfl
  have hInt80 : (-83575266554114182323525956619 : Int) * 1099511627776 < ((-4925070340 : Int)+1) * 18658003041652571045053333504000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5312315799224864908318913593343 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P03AtanValue.lo))) = N3.frac (-4925070340) 1099511627776 := root129_rdn_cert (-4925070340 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (373160060833051420901066670080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-4925070121 : Int)-1) * 373160060833051420901066670080000 < (-1671505257251751154854911414397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95549442668478280389111398268927 rfl
  have hInt84 : (-1671505257251751154854911414397 : Int) * 1099511627776 ≤ (-4925070121 : Int) * 373160060833051420901066670080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277610618164573140511955271811072 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P03AtanValue.hi))) = N3.frac (-4925070121) 1099511627776 := root129_rup_cert (-4925070121 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082P03.g.lo = N3.frac (-1231267585) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-4925070340 : Int) * 274877906944 = (-1231267585 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P03AtanValue.lo))) = q11EdgeS004G006082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082P03.g.hi = N3.frac (-4925070121) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-4925070121 : Int) * 1099511627776 = (-4925070121 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P03AtanValue.hi))) = q11EdgeS004G006082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082P03.l.lo = N3.frac (145158824239) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (145158824239 : Int) * 274877906944 = (145158824239 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.lo) = q11EdgeS004G006082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082P03.l.hi = N3.frac (580635297093) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (580635297093 : Int) * 1099511627776 = (580635297093 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P03LogValue.hi) = q11EdgeS004G006082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082P03.a.lo = N3.frac (1316592878375) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1316592878375 : Int) * 1099511627776 = (1316592878375 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G006082P03AtanValue.lo = q11EdgeS004G006082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082P03.a.hi = N3.frac (1316592878377) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1316592878377 : Int) * 1099511627776 = (1316592878377 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G006082P03AtanValue.hi = q11EdgeS004G006082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082P03_exact : edge (q11EdgeS004G006082X - pinnedEdge 3) q11EdgeS004G006082Y = q11EdgeS004G006082P03 := by
  rw [q11EdgeS004G006082P03U_exact]
  exact q11EdgeS004G006082P03AtU_exact

end Li2Lean.P0.Q11Data
end
