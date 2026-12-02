/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G007.Coordinates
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
def q11EdgeS001G007082P03U : Rat := ((2225462713375001361471 : Rat) / 1251660586461556551250)
def q11EdgeS001G007082P03LogArgument : Rat := ((4963569640451234351709172932751103603283841 : Rat) / 1566654223701287683032462515001793876562500)
def q11EdgeS001G007082P03AtanArgument : Rat := ((2225462713375001361471 : Rat) / 104332889487500000000)
theorem q11EdgeS001G007082P03U_exact : q11EdgeS001G007082X - pinnedEdge 3 = q11EdgeS001G007082P03U := by
  have hBridge1 : q11EdgeS001G007082X = N3.frac (12031002319653896824009) (5006642345846226205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006642345846226205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251660586461556551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031002319653896824009 : Int) * 32 - (20 : Int) * 5006642345846226205000) * (1251660586461556551250 : Int) = (2225462713375001361471 : Int) * 5006642345846226205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G007082X - pinnedEdge 3) = N3.frac (2225462713375001361471) (1251660586461556551250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G007082P03U = N3.frac (2225462713375001361471) (1251660586461556551250) := rfl
  have hInt9 : (1251660586461556551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251660586461556551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2225462713375001361471 : Int) * 1251660586461556551250 = (2225462713375001361471 : Int) * 1251660586461556551250 := rfl
  have hBridge12 : (q11EdgeS001G007082X - pinnedEdge 3) = q11EdgeS001G007082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G007082P03LogArgument_exact : q11EdgeS001G007082P03U ^ 2 + q11EdgeS001G007082Y ^ 2 = q11EdgeS001G007082P03LogArgument := by
  have hBridge1 : q11EdgeS001G007082P03U = N3.frac (2225462713375001361471) (1251660586461556551250) := rfl
  have hInt2 : (1251660586461556551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251660586461556551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566654223701287683032462515001793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2225462713375001361471 : Int) * (2225462713375001361471 : Int) * (1566654223701287683032462515001793876562500 : Int) = (4952684288622423463696516682751103603283841 : Int) * 1251660586461556551250 * 1251660586461556551250 := rfl
  have hBridge6 : (q11EdgeS001G007082P03U * q11EdgeS001G007082P03U) = N3.frac (4952684288622423463696516682751103603283841) (1566654223701287683032462515001793876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03U ^ 2) = (q11EdgeS001G007082P03U * q11EdgeS001G007082P03U) := pow_two q11EdgeS001G007082P03U
  have hBridge8 : (q11EdgeS001G007082P03U ^ 2) = N3.frac (4952684288622423463696516682751103603283841) (1566654223701287683032462515001793876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt10 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002658703168824117140776009601148081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83466311590000000 : Int) * (83466311590000000 : Int) * (1002658703168824117140776009601148081 : Int) = (6966625170438968328100000000000000 : Int) * 1001328469169245241 * 1001328469169245241 := rfl
  have hBridge14 : (q11EdgeS001G007082Y * q11EdgeS001G007082Y) = N3.frac (6966625170438968328100000000000000) (1002658703168824117140776009601148081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G007082Y ^ 2) = (q11EdgeS001G007082Y * q11EdgeS001G007082Y) := pow_two q11EdgeS001G007082Y
  have hBridge16 : (q11EdgeS001G007082Y ^ 2) = N3.frac (6966625170438968328100000000000000) (1002658703168824117140776009601148081) := hBridge15.trans hBridge14
  have hInt17 : (1566654223701287683032462515001793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002658703168824117140776009601148081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1566654223701287683032462515001793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4952684288622423463696516682751103603283841 : Int) * 1002658703168824117140776009601148081 + (6966625170438968328100000000000000 : Int) * 1566654223701287683032462515001793876562500) * (1566654223701287683032462515001793876562500 : Int) = (4963569640451234351709172932751103603283841 : Int) * 1566654223701287683032462515001793876562500 * 1002658703168824117140776009601148081 := rfl
  have hBridge21 : ((q11EdgeS001G007082P03U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = N3.frac (4963569640451234351709172932751103603283841) (1566654223701287683032462515001793876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G007082P03LogArgument = N3.frac (4963569640451234351709172932751103603283841) (1566654223701287683032462515001793876562500) := rfl
  have hInt23 : (1566654223701287683032462515001793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566654223701287683032462515001793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4963569640451234351709172932751103603283841 : Int) * 1566654223701287683032462515001793876562500 = (4963569640451234351709172932751103603283841 : Int) * 1566654223701287683032462515001793876562500 := rfl
  have hBridge26 : ((q11EdgeS001G007082P03U ^ 2) + (q11EdgeS001G007082Y ^ 2)) = q11EdgeS001G007082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G007082P03AtanArgument_exact : q11EdgeS001G007082P03U / q11EdgeS001G007082Y = q11EdgeS001G007082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G007082P03U = N3.frac (2225462713375001361471) (1251660586461556551250) := rfl
  have hBridge2 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
  have hInt3 : (1251660586461556551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (104332889487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (83466311590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2225462713375001361471 : Int) * 1001328469169245241 * (104332889487500000000 : Int) = (2225462713375001361471 : Int) * 1251660586461556551250 * (83466311590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G007082P03U / q11EdgeS001G007082Y) = N3.frac (2225462713375001361471) (104332889487500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G007082P03AtanArgument = N3.frac (2225462713375001361471) (104332889487500000000) := rfl
  have hInt10 : (104332889487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (104332889487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2225462713375001361471 : Int) * 104332889487500000000 = (2225462713375001361471 : Int) * 104332889487500000000 := rfl
  have hBridge13 : (q11EdgeS001G007082P03U / q11EdgeS001G007082Y) = q11EdgeS001G007082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G007082P03LogK : Int := 2
def q11EdgeS001G007082P03LogDown : Rat := ((870884980933 : Rat) / 1099511627776)
def q11EdgeS001G007082P03LogUp : Rat := ((435442490467 : Rat) / 549755813888)
def q11EdgeS001G007082P03LogY : Rat := ((-228626646843 : Rat) / 1970396608709)
theorem q11EdgeS001G007082P03LogK_exact : logRed q11EdgeS001G007082P03LogArgument = q11EdgeS001G007082P03LogK := by
  have hBridge1 : q11EdgeS001G007082P03LogArgument = N3.frac (4963569640451234351709172932751103603283841) (1566654223701287683032462515001793876562500) := rfl
  have hInt2 : (1566654223701287683032462515001793876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-256141561018884425677924062527485773532239 : Int) * 4963569640451234351709172932751103603283841 + (811523344907238504867682560616622660188660 : Int) * 1566654223701287683032462515001793876562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G007082P03LogArgument.num = (4963569640451234351709172932751103603283841 : Int) ∧ q11EdgeS001G007082P03LogArgument.den = (1566654223701287683032462515001793876562500 : Nat) := N3.canonical hInt2 (-256141561018884425677924062527485773532239) (811523344907238504867682560616622660188660) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4963569640451234351709172932751103603283841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4963569640451234351709172932751103603283841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4963569640451234351709172932751103603283841 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1566654223701287683032462515001793876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1566654223701287683032462515001793876562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1566654223701287683032462515001793876562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1566654223701287683032462515001793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3133308447402575366064925030003587753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4963569640451234351709172932751103603283841 : Int) * 1 * (3133308447402575366064925030003587753125000 : Int) = (4963569640451234351709172932751103603283841 : Int) * 1566654223701287683032462515001793876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G007082P03LogArgument / pow2z (1 : Int)) = N3.frac (4963569640451234351709172932751103603283841) (3133308447402575366064925030003587753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3133308447402575366064925030003587753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3133308447402575366064925030003587753124999 rfl
  have hInt41 : (4 : Int) * 3133308447402575366064925030003587753125000 < (4963569640451234351709172932751103603283841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2357475131743401590867818678238959797351522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G007082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G007082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G007082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4963569640451234351709172932751103603283841 : Int) - (Nat.log2 1566654223701287683032462515001793876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G007082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G007082P03LogDown_exact : rdn (q11EdgeS001G007082P03LogArgument / pow2z q11EdgeS001G007082P03LogK) = q11EdgeS001G007082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G007082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P03LogArgument = N3.frac (4963569640451234351709172932751103603283841) (1566654223701287683032462515001793876562500) := rfl
  have hInt10 : (1566654223701287683032462515001793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4963569640451234351709172932751103603283841 : Int) * 1 * (6266616894805150732129850060007175506250000 : Int) = (4963569640451234351709172932751103603283841 : Int) * 1566654223701287683032462515001793876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P03LogArgument / pow2z q11EdgeS001G007082P03LogK) = N3.frac (4963569640451234351709172932751103603283841) (6266616894805150732129850060007175506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6266616894805150732129850060007175506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870884980933 : Int) * 6266616894805150732129850060007175506250000 ≤ (4963569640451234351709172932751103603283841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5272375095105359050347758103319084536317616 rfl
  have hInt18 : (4963569640451234351709172932751103603283841 : Int) * 1099511627776 < ((870884980933 : Int)+1) * 6266616894805150732129850060007175506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 994241799699791681782091956688090969932383 rfl
  have hBridge19 : (rdn (q11EdgeS001G007082P03LogArgument / pow2z q11EdgeS001G007082P03LogK)) = N3.frac (870884980933) 1099511627776 := root129_rdn_cert (870884980933 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P03LogDown = N3.frac (870884980933) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870884980933 : Int) * 1099511627776 = (870884980933 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G007082P03LogArgument / pow2z q11EdgeS001G007082P03LogK)) = q11EdgeS001G007082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P03LogUp_exact : rup (q11EdgeS001G007082P03LogArgument / pow2z q11EdgeS001G007082P03LogK) = q11EdgeS001G007082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G007082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G007082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G007082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P03LogArgument = N3.frac (4963569640451234351709172932751103603283841) (1566654223701287683032462515001793876562500) := rfl
  have hInt10 : (1566654223701287683032462515001793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6266616894805150732129850060007175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4963569640451234351709172932751103603283841 : Int) * 1 * (6266616894805150732129850060007175506250000 : Int) = (4963569640451234351709172932751103603283841 : Int) * 1566654223701287683032462515001793876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P03LogArgument / pow2z q11EdgeS001G007082P03LogK) = N3.frac (4963569640451234351709172932751103603283841) (6266616894805150732129850060007175506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6266616894805150732129850060007175506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870884980934 : Int)-1) * 6266616894805150732129850060007175506250000 < (4963569640451234351709172932751103603283841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5272375095105359050347758103319084536317615 rfl
  have hInt18 : (4963569640451234351709172932751103603283841 : Int) * 1099511627776 ≤ (870884980934 : Int) * 6266616894805150732129850060007175506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 994241799699791681782091956688090969932384 rfl
  have hBridge19 : (rup (q11EdgeS001G007082P03LogArgument / pow2z q11EdgeS001G007082P03LogK)) = N3.frac (870884980934) 1099511627776 := root129_rup_cert (870884980934 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G007082P03LogUp = N3.frac (435442490467) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870884980934 : Int) * 549755813888 = (435442490467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G007082P03LogArgument / pow2z q11EdgeS001G007082P03LogK)) = q11EdgeS001G007082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G007082P03LogY_exact : logCoordinate q11EdgeS001G007082P03LogDown = q11EdgeS001G007082P03LogY := by
  have hBridge1 : q11EdgeS001G007082P03LogDown = N3.frac (870884980933) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((870884980933 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-228626646843 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G007082P03LogDown - (1 : Rat)) = N3.frac (-228626646843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((870884980933 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1970396608709 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G007082P03LogDown + (1 : Rat)) = N3.frac (1970396608709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-228626646843 : Int) * 1099511627776 * (1970396608709 : Int) = (-228626646843 : Int) * 1099511627776 * (1970396608709 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G007082P03LogDown - (1 : Rat)) / (q11EdgeS001G007082P03LogDown + (1 : Rat))) = N3.frac (-228626646843) (1970396608709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G007082P03LogDown = ((q11EdgeS001G007082P03LogDown - (1 : Rat)) / (q11EdgeS001G007082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G007082P03LogDown = N3.frac (-228626646843) (1970396608709) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt23 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-228626646843 : Int) * 1970396608709 = (-228626646843 : Int) * 1970396608709 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G007082P03LogDown = q11EdgeS001G007082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G007082P03LogH0 : Rat := ((48737097049655530164069015336419712931344829725413791636340569525103170122154157794580579967890877334404939615574505582794996 : Rat) / 48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055)
def q11EdgeS001G007082P03LogH1 : Rat := ((12598528034370244126365819032929413584140574738220934130019884865075198084857194472952433987826940727 : Rat) / 37489802720938204983575262600063327490997881430404482427556936920429290006174062408121242442046504965)
def q11EdgeS001G007082P03LogH2 : Rat := ((650002214647497565804646763583967568817317763603683160229449095843453097376 : Rat) / 3218730369059407882367366549452814187026200249510507941787349231392505158255)
def q11EdgeS001G007082P03LogH3 : Rat := ((167564053947644538461834871798752184581863783345735 : Rat) / 1160660836666930663382732849013845528431072312313597)
def q11EdgeS001G007082P03LogH4 : Rat := ((43177522044551273177913332 : Rat) / 384363816765580877410021419)
def q11EdgeS001G007082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P03LogP1 : Rat := ((52270143646673841866649 : Rat) / 3882462795611928054646681)
def q11EdgeS001G007082P03LogP2 : Rat := ((2732167916843917795645318076185757008698489201 : Rat) / 15073517359310787836139387649530461408195744315761)
def q11EdgeS001G007082P03LogP3 : Rat := ((142810809480265215268881064485789841079915654136258291339228008557449 : Rat) / 58522370346534688770315755444596621582294549991100144396133622388954639241)
def q11EdgeS001G007082P03LogP4 : Rat := ((7464741525831233306719362372545990751949377775114686371626617886872805144684028379913618401 : Rat) / 227210925581443666567122803636747439339381099578208984409435981335935090946509469140128742073009121)
def q11EdgeS001G007082P03LogP5 : Rat := ((390183111840489839859379070925251899241288974584459200624699210428705583750946999631954231094716714006705714608249 : Rat) / 882137965326505517520764285274740517394419022661632567353074197962400650678121899371264880700480810437365187390296145377401)
def q11EdgeS001G007082P03LogP6 : Rat := ((20394927304408609084870791685258301978898848219061008205366175771506351807353718577382544120371784427876205339110393909170691973933387601 : Rat) / 3424867830976962668188817835056000520319600385053924772235697207860723170306795765533989920847950775107414341382575327441205631767033191096457056081)
theorem q11EdgeS001G007082P03LogH6_exact : hsum (q11EdgeS001G007082P03LogY ^ 2) 6 0 = q11EdgeS001G007082P03LogH6 := by
  have hBridge1 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt2 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge6 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge8 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G007082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G007082P03LogH5_exact : hsum (q11EdgeS001G007082P03LogY ^ 2) 5 1 = q11EdgeS001G007082P03LogH5 := by
  have hBridge1 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt2 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge6 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge8 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52270143646673841866649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3882462795611928054646681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH6)) = q11EdgeS001G007082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P03LogY ^ 2) 5 0 q11EdgeS001G007082P03LogH6 q11EdgeS001G007082P03LogH5 q11EdgeS001G007082P03LogH6_exact hBridge32
theorem q11EdgeS001G007082P03LogH4_exact : hsum (q11EdgeS001G007082P03LogY ^ 2) 4 2 = q11EdgeS001G007082P03LogH4 := by
  have hBridge1 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt2 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge6 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge8 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P03LogH4 = N3.frac (43177522044551273177913332) (384363816765580877410021419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42707090751731208601113491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52270143646673841866649 : Int) * (1 : Int) * (42707090751731208601113491 : Int) = (52270143646673841866649 : Int) * 3882462795611928054646681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH5) = N3.frac (52270143646673841866649) (42707090751731208601113491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42707090751731208601113491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384363816765580877410021419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42707090751731208601113491 + (52270143646673841866649 : Int) * 9) * (384363816765580877410021419 : Int) = (43177522044551273177913332 : Int) * 9 * 42707090751731208601113491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH5)) = N3.frac (43177522044551273177913332) (384363816765580877410021419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384363816765580877410021419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384363816765580877410021419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43177522044551273177913332 : Int) * 384363816765580877410021419 = (43177522044551273177913332 : Int) * 384363816765580877410021419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH5)) = q11EdgeS001G007082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P03LogY ^ 2) 4 1 q11EdgeS001G007082P03LogH5 q11EdgeS001G007082P03LogH4 q11EdgeS001G007082P03LogH5_exact hBridge32
theorem q11EdgeS001G007082P03LogH3_exact : hsum (q11EdgeS001G007082P03LogY ^ 2) 3 3 = q11EdgeS001G007082P03LogH3 := by
  have hBridge1 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt2 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge6 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge8 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P03LogH3 = N3.frac (167564053947644538461834871798752184581863783345735) (1160660836666930663382732849013845528431072312313597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P03LogH4 = N3.frac (43177522044551273177913332) (384363816765580877410021419) := rfl
  have hInt19 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384363816765580877410021419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165808690952418666197533264144835075490153187473371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52270143646673841866649 : Int) * (43177522044551273177913332 : Int) * (165808690952418666197533264144835075490153187473371 : Int) = (250766142175124609185943950559587013101513696052 : Int) * 3882462795611928054646681 * 384363816765580877410021419 := rfl
  have hBridge23 : ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH4) = N3.frac (250766142175124609185943950559587013101513696052) (165808690952418666197533264144835075490153187473371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165808690952418666197533264144835075490153187473371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1160660836666930663382732849013845528431072312313597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165808690952418666197533264144835075490153187473371 + (250766142175124609185943950559587013101513696052 : Int) * 7) * (1160660836666930663382732849013845528431072312313597 : Int) = (167564053947644538461834871798752184581863783345735 : Int) * 7 * 165808690952418666197533264144835075490153187473371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH4)) = N3.frac (167564053947644538461834871798752184581863783345735) (1160660836666930663382732849013845528431072312313597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1160660836666930663382732849013845528431072312313597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1160660836666930663382732849013845528431072312313597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167564053947644538461834871798752184581863783345735 : Int) * 1160660836666930663382732849013845528431072312313597 = (167564053947644538461834871798752184581863783345735 : Int) * 1160660836666930663382732849013845528431072312313597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH4)) = q11EdgeS001G007082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P03LogY ^ 2) 3 2 q11EdgeS001G007082P03LogH4 q11EdgeS001G007082P03LogH3 q11EdgeS001G007082P03LogH4_exact hBridge32
theorem q11EdgeS001G007082P03LogH2_exact : hsum (q11EdgeS001G007082P03LogY ^ 2) 2 4 = q11EdgeS001G007082P03LogH2 := by
  have hBridge1 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt2 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge6 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge8 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P03LogH2 = N3.frac (650002214647497565804646763583967568817317763603683160229449095843453097376) (3218730369059407882367366549452814187026200249510507941787349231392505158255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P03LogH3 = N3.frac (167564053947644538461834871798752184581863783345735) (1160660836666930663382732849013845528431072312313597) := rfl
  have hInt19 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1160660836666930663382732849013845528431072312313597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (643746073811881576473473309890562837405240049902101588357469846278501031651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52270143646673841866649 : Int) * (167564053947644538461834871798752184581863783345735 : Int) * (643746073811881576473473309890562837405240049902101588357469846278501031651 : Int) = (1251228167123197866234690738680946282415542740316314374395849912990413145 : Int) * 3882462795611928054646681 * 1160660836666930663382732849013845528431072312313597 := rfl
  have hBridge23 : ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH3) = N3.frac (1251228167123197866234690738680946282415542740316314374395849912990413145) (643746073811881576473473309890562837405240049902101588357469846278501031651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (643746073811881576473473309890562837405240049902101588357469846278501031651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3218730369059407882367366549452814187026200249510507941787349231392505158255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 643746073811881576473473309890562837405240049902101588357469846278501031651 + (1251228167123197866234690738680946282415542740316314374395849912990413145 : Int) * 5) * (3218730369059407882367366549452814187026200249510507941787349231392505158255 : Int) = (650002214647497565804646763583967568817317763603683160229449095843453097376 : Int) * 5 * 643746073811881576473473309890562837405240049902101588357469846278501031651 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH3)) = N3.frac (650002214647497565804646763583967568817317763603683160229449095843453097376) (3218730369059407882367366549452814187026200249510507941787349231392505158255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3218730369059407882367366549452814187026200249510507941787349231392505158255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3218730369059407882367366549452814187026200249510507941787349231392505158255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (650002214647497565804646763583967568817317763603683160229449095843453097376 : Int) * 3218730369059407882367366549452814187026200249510507941787349231392505158255 = (650002214647497565804646763583967568817317763603683160229449095843453097376 : Int) * 3218730369059407882367366549452814187026200249510507941787349231392505158255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH3)) = q11EdgeS001G007082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P03LogY ^ 2) 2 3 q11EdgeS001G007082P03LogH3 q11EdgeS001G007082P03LogH2 q11EdgeS001G007082P03LogH3_exact hBridge32
theorem q11EdgeS001G007082P03LogH1_exact : hsum (q11EdgeS001G007082P03LogY ^ 2) 1 5 = q11EdgeS001G007082P03LogH1 := by
  have hBridge1 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt2 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge6 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge8 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P03LogH1 = N3.frac (12598528034370244126365819032929413584140574738220934130019884865075198084857194472952433987826940727) (37489802720938204983575262600063327490997881430404482427556936920429290006174062408121242442046504965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P03LogH2 = N3.frac (650002214647497565804646763583967568817317763603683160229449095843453097376) (3218730369059407882367366549452814187026200249510507941787349231392505158255) := rfl
  have hInt19 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3218730369059407882367366549452814187026200249510507941787349231392505158255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12496600906979401661191754200021109163665960476801494142518978973476430002058020802707080814015501655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52270143646673841866649 : Int) * (650002214647497565804646763583967568817317763603683160229449095843453097376 : Int) * (12496600906979401661191754200021109163665960476801494142518978973476430002058020802707080814015501655 : Int) = (33975709130280821724688277636101473491538087139813329166968630532922694266391223415117724603813024 : Int) * 3882462795611928054646681 * 3218730369059407882367366549452814187026200249510507941787349231392505158255 := rfl
  have hBridge23 : ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH2) = N3.frac (33975709130280821724688277636101473491538087139813329166968630532922694266391223415117724603813024) (12496600906979401661191754200021109163665960476801494142518978973476430002058020802707080814015501655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12496600906979401661191754200021109163665960476801494142518978973476430002058020802707080814015501655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37489802720938204983575262600063327490997881430404482427556936920429290006174062408121242442046504965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12496600906979401661191754200021109163665960476801494142518978973476430002058020802707080814015501655 + (33975709130280821724688277636101473491538087139813329166968630532922694266391223415117724603813024 : Int) * 3) * (37489802720938204983575262600063327490997881430404482427556936920429290006174062408121242442046504965 : Int) = (12598528034370244126365819032929413584140574738220934130019884865075198084857194472952433987826940727 : Int) * 3 * 12496600906979401661191754200021109163665960476801494142518978973476430002058020802707080814015501655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH2)) = N3.frac (12598528034370244126365819032929413584140574738220934130019884865075198084857194472952433987826940727) (37489802720938204983575262600063327490997881430404482427556936920429290006174062408121242442046504965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37489802720938204983575262600063327490997881430404482427556936920429290006174062408121242442046504965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37489802720938204983575262600063327490997881430404482427556936920429290006174062408121242442046504965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12598528034370244126365819032929413584140574738220934130019884865075198084857194472952433987826940727 : Int) * 37489802720938204983575262600063327490997881430404482427556936920429290006174062408121242442046504965 = (12598528034370244126365819032929413584140574738220934130019884865075198084857194472952433987826940727 : Int) * 37489802720938204983575262600063327490997881430404482427556936920429290006174062408121242442046504965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH2)) = q11EdgeS001G007082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P03LogY ^ 2) 1 4 q11EdgeS001G007082P03LogH2 q11EdgeS001G007082P03LogH1 q11EdgeS001G007082P03LogH2_exact hBridge32
theorem q11EdgeS001G007082P03LogH0_exact : hsum (q11EdgeS001G007082P03LogY ^ 2) 0 6 = q11EdgeS001G007082P03LogH0 := by
  have hBridge1 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt2 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge6 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge8 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G007082P03LogH0 = N3.frac (48737097049655530164069015336419712931344829725413791636340569525103170122154157794580579967890877334404939615574505582794996) (48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G007082P03LogH1 = N3.frac (12598528034370244126365819032929413584140574738220934130019884865075198084857194472952433987826940727) (37489802720938204983575262600063327490997881430404482427556936920429290006174062408121242442046504965) := rfl
  have hInt19 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37489802720938204983575262600063327490997881430404482427556936920429290006174062408121242442046504965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52270143646673841866649 : Int) * (12598528034370244126365819032929413584140574738220934130019884865075198084857194472952433987826940727 : Int) * (48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 : Int) = (219508956697726700426979646308984474651783479024000431921488637171134334857453329161011529364432760349854309108217587037941 : Int) * 3882462795611928054646681 * 37489802720938204983575262600063327490997881430404482427556936920429290006174062408121242442046504965 := rfl
  have hBridge23 : ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH1) = N3.frac (219508956697726700426979646308984474651783479024000431921488637171134334857453329161011529364432760349854309108217587037941) (48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 + (219508956697726700426979646308984474651783479024000431921488637171134334857453329161011529364432760349854309108217587037941 : Int) * 1) * (48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 : Int) = (48737097049655530164069015336419712931344829725413791636340569525103170122154157794580579967890877334404939615574505582794996 : Int) * 1 * 48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH1)) = N3.frac (48737097049655530164069015336419712931344829725413791636340569525103170122154157794580579967890877334404939615574505582794996) (48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48737097049655530164069015336419712931344829725413791636340569525103170122154157794580579967890877334404939615574505582794996 : Int) * 48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 = (48737097049655530164069015336419712931344829725413791636340569525103170122154157794580579967890877334404939615574505582794996 : Int) * 48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G007082P03LogY ^ 2) * q11EdgeS001G007082P03LogH1)) = q11EdgeS001G007082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G007082P03LogY ^ 2) 0 5 q11EdgeS001G007082P03LogH1 q11EdgeS001G007082P03LogH0 q11EdgeS001G007082P03LogH1_exact hBridge32
theorem q11EdgeS001G007082P03LogP0_exact : (q11EdgeS001G007082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P03LogP0 := by
  have hBridge1 : q11EdgeS001G007082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G007082P03LogP1_exact : (q11EdgeS001G007082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P03LogP1 := by
  have hBridge1 : q11EdgeS001G007082P03LogP1 = N3.frac (52270143646673841866649) (3882462795611928054646681) := rfl
  have hBridge2 : q11EdgeS001G007082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt4 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge8 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge10 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52270143646673841866649 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1 * 3882462795611928054646681 := rfl
  have hBridge15 : (q11EdgeS001G007082P03LogP0 * (q11EdgeS001G007082P03LogY ^ 2)) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52270143646673841866649 : Int) * 3882462795611928054646681 = (52270143646673841866649 : Int) * 3882462795611928054646681 := rfl
  have hBridge19 : (q11EdgeS001G007082P03LogP0 * (q11EdgeS001G007082P03LogY ^ 2)) = q11EdgeS001G007082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P03LogY ^ 2) 0 q11EdgeS001G007082P03LogP0 q11EdgeS001G007082P03LogP1 q11EdgeS001G007082P03LogP0_exact hBridge19
theorem q11EdgeS001G007082P03LogP2_exact : (q11EdgeS001G007082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P03LogP2 := by
  have hBridge1 : q11EdgeS001G007082P03LogP2 = N3.frac (2732167916843917795645318076185757008698489201) (15073517359310787836139387649530461408195744315761) := rfl
  have hBridge2 : q11EdgeS001G007082P03LogP1 = N3.frac (52270143646673841866649) (3882462795611928054646681) := rfl
  have hBridge3 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt4 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge8 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge10 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge9.trans hBridge8
  have hInt11 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15073517359310787836139387649530461408195744315761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52270143646673841866649 : Int) * (52270143646673841866649 : Int) * (15073517359310787836139387649530461408195744315761 : Int) = (2732167916843917795645318076185757008698489201 : Int) * 3882462795611928054646681 * 3882462795611928054646681 := rfl
  have hBridge15 : (q11EdgeS001G007082P03LogP1 * (q11EdgeS001G007082P03LogY ^ 2)) = N3.frac (2732167916843917795645318076185757008698489201) (15073517359310787836139387649530461408195744315761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15073517359310787836139387649530461408195744315761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15073517359310787836139387649530461408195744315761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2732167916843917795645318076185757008698489201 : Int) * 15073517359310787836139387649530461408195744315761 = (2732167916843917795645318076185757008698489201 : Int) * 15073517359310787836139387649530461408195744315761 := rfl
  have hBridge19 : (q11EdgeS001G007082P03LogP1 * (q11EdgeS001G007082P03LogY ^ 2)) = q11EdgeS001G007082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P03LogY ^ 2) 1 q11EdgeS001G007082P03LogP1 q11EdgeS001G007082P03LogP2 q11EdgeS001G007082P03LogP1_exact hBridge19
theorem q11EdgeS001G007082P03LogP3_exact : (q11EdgeS001G007082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P03LogP3 := by
  have hBridge1 : q11EdgeS001G007082P03LogP3 = N3.frac (142810809480265215268881064485789841079915654136258291339228008557449) (58522370346534688770315755444596621582294549991100144396133622388954639241) := rfl
  have hBridge2 : q11EdgeS001G007082P03LogP2 = N3.frac (2732167916843917795645318076185757008698489201) (15073517359310787836139387649530461408195744315761) := rfl
  have hBridge3 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt4 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge8 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge10 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge9.trans hBridge8
  have hInt11 : (15073517359310787836139387649530461408195744315761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58522370346534688770315755444596621582294549991100144396133622388954639241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2732167916843917795645318076185757008698489201 : Int) * (52270143646673841866649 : Int) * (58522370346534688770315755444596621582294549991100144396133622388954639241 : Int) = (142810809480265215268881064485789841079915654136258291339228008557449 : Int) * 15073517359310787836139387649530461408195744315761 * 3882462795611928054646681 := rfl
  have hBridge15 : (q11EdgeS001G007082P03LogP2 * (q11EdgeS001G007082P03LogY ^ 2)) = N3.frac (142810809480265215268881064485789841079915654136258291339228008557449) (58522370346534688770315755444596621582294549991100144396133622388954639241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58522370346534688770315755444596621582294549991100144396133622388954639241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58522370346534688770315755444596621582294549991100144396133622388954639241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (142810809480265215268881064485789841079915654136258291339228008557449 : Int) * 58522370346534688770315755444596621582294549991100144396133622388954639241 = (142810809480265215268881064485789841079915654136258291339228008557449 : Int) * 58522370346534688770315755444596621582294549991100144396133622388954639241 := rfl
  have hBridge19 : (q11EdgeS001G007082P03LogP2 * (q11EdgeS001G007082P03LogY ^ 2)) = q11EdgeS001G007082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P03LogY ^ 2) 2 q11EdgeS001G007082P03LogP2 q11EdgeS001G007082P03LogP3 q11EdgeS001G007082P03LogP2_exact hBridge19
theorem q11EdgeS001G007082P03LogP4_exact : (q11EdgeS001G007082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P03LogP4 := by
  have hBridge1 : q11EdgeS001G007082P03LogP4 = N3.frac (7464741525831233306719362372545990751949377775114686371626617886872805144684028379913618401) (227210925581443666567122803636747439339381099578208984409435981335935090946509469140128742073009121) := rfl
  have hBridge2 : q11EdgeS001G007082P03LogP3 = N3.frac (142810809480265215268881064485789841079915654136258291339228008557449) (58522370346534688770315755444596621582294549991100144396133622388954639241) := rfl
  have hBridge3 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt4 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge8 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge10 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge9.trans hBridge8
  have hInt11 : (58522370346534688770315755444596621582294549991100144396133622388954639241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (227210925581443666567122803636747439339381099578208984409435981335935090946509469140128742073009121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (142810809480265215268881064485789841079915654136258291339228008557449 : Int) * (52270143646673841866649 : Int) * (227210925581443666567122803636747439339381099578208984409435981335935090946509469140128742073009121 : Int) = (7464741525831233306719362372545990751949377775114686371626617886872805144684028379913618401 : Int) * 58522370346534688770315755444596621582294549991100144396133622388954639241 * 3882462795611928054646681 := rfl
  have hBridge15 : (q11EdgeS001G007082P03LogP3 * (q11EdgeS001G007082P03LogY ^ 2)) = N3.frac (7464741525831233306719362372545990751949377775114686371626617886872805144684028379913618401) (227210925581443666567122803636747439339381099578208984409435981335935090946509469140128742073009121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227210925581443666567122803636747439339381099578208984409435981335935090946509469140128742073009121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (227210925581443666567122803636747439339381099578208984409435981335935090946509469140128742073009121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7464741525831233306719362372545990751949377775114686371626617886872805144684028379913618401 : Int) * 227210925581443666567122803636747439339381099578208984409435981335935090946509469140128742073009121 = (7464741525831233306719362372545990751949377775114686371626617886872805144684028379913618401 : Int) * 227210925581443666567122803636747439339381099578208984409435981335935090946509469140128742073009121 := rfl
  have hBridge19 : (q11EdgeS001G007082P03LogP3 * (q11EdgeS001G007082P03LogY ^ 2)) = q11EdgeS001G007082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P03LogY ^ 2) 3 q11EdgeS001G007082P03LogP3 q11EdgeS001G007082P03LogP4 q11EdgeS001G007082P03LogP3_exact hBridge19
theorem q11EdgeS001G007082P03LogP5_exact : (q11EdgeS001G007082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P03LogP5 := by
  have hBridge1 : q11EdgeS001G007082P03LogP5 = N3.frac (390183111840489839859379070925251899241288974584459200624699210428705583750946999631954231094716714006705714608249) (882137965326505517520764285274740517394419022661632567353074197962400650678121899371264880700480810437365187390296145377401) := rfl
  have hBridge2 : q11EdgeS001G007082P03LogP4 = N3.frac (7464741525831233306719362372545990751949377775114686371626617886872805144684028379913618401) (227210925581443666567122803636747439339381099578208984409435981335935090946509469140128742073009121) := rfl
  have hBridge3 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt4 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge8 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge10 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge9.trans hBridge8
  have hInt11 : (227210925581443666567122803636747439339381099578208984409435981335935090946509469140128742073009121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (882137965326505517520764285274740517394419022661632567353074197962400650678121899371264880700480810437365187390296145377401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7464741525831233306719362372545990751949377775114686371626617886872805144684028379913618401 : Int) * (52270143646673841866649 : Int) * (882137965326505517520764285274740517394419022661632567353074197962400650678121899371264880700480810437365187390296145377401 : Int) = (390183111840489839859379070925251899241288974584459200624699210428705583750946999631954231094716714006705714608249 : Int) * 227210925581443666567122803636747439339381099578208984409435981335935090946509469140128742073009121 * 3882462795611928054646681 := rfl
  have hBridge15 : (q11EdgeS001G007082P03LogP4 * (q11EdgeS001G007082P03LogY ^ 2)) = N3.frac (390183111840489839859379070925251899241288974584459200624699210428705583750946999631954231094716714006705714608249) (882137965326505517520764285274740517394419022661632567353074197962400650678121899371264880700480810437365187390296145377401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (882137965326505517520764285274740517394419022661632567353074197962400650678121899371264880700480810437365187390296145377401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (882137965326505517520764285274740517394419022661632567353074197962400650678121899371264880700480810437365187390296145377401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (390183111840489839859379070925251899241288974584459200624699210428705583750946999631954231094716714006705714608249 : Int) * 882137965326505517520764285274740517394419022661632567353074197962400650678121899371264880700480810437365187390296145377401 = (390183111840489839859379070925251899241288974584459200624699210428705583750946999631954231094716714006705714608249 : Int) * 882137965326505517520764285274740517394419022661632567353074197962400650678121899371264880700480810437365187390296145377401 := rfl
  have hBridge19 : (q11EdgeS001G007082P03LogP4 * (q11EdgeS001G007082P03LogY ^ 2)) = q11EdgeS001G007082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P03LogY ^ 2) 4 q11EdgeS001G007082P03LogP4 q11EdgeS001G007082P03LogP5 q11EdgeS001G007082P03LogP4_exact hBridge19
theorem q11EdgeS001G007082P03LogP6_exact : (q11EdgeS001G007082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P03LogP6 := by
  have hBridge1 : q11EdgeS001G007082P03LogP6 = N3.frac (20394927304408609084870791685258301978898848219061008205366175771506351807353718577382544120371784427876205339110393909170691973933387601) (3424867830976962668188817835056000520319600385053924772235697207860723170306795765533989920847950775107414341382575327441205631767033191096457056081) := rfl
  have hBridge2 : q11EdgeS001G007082P03LogP5 = N3.frac (390183111840489839859379070925251899241288974584459200624699210428705583750946999631954231094716714006705714608249) (882137965326505517520764285274740517394419022661632567353074197962400650678121899371264880700480810437365187390296145377401) := rfl
  have hBridge3 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hInt4 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge8 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge10 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge9.trans hBridge8
  have hInt11 : (882137965326505517520764285274740517394419022661632567353074197962400650678121899371264880700480810437365187390296145377401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3424867830976962668188817835056000520319600385053924772235697207860723170306795765533989920847950775107414341382575327441205631767033191096457056081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (390183111840489839859379070925251899241288974584459200624699210428705583750946999631954231094716714006705714608249 : Int) * (52270143646673841866649 : Int) * (3424867830976962668188817835056000520319600385053924772235697207860723170306795765533989920847950775107414341382575327441205631767033191096457056081 : Int) = (20394927304408609084870791685258301978898848219061008205366175771506351807353718577382544120371784427876205339110393909170691973933387601 : Int) * 882137965326505517520764285274740517394419022661632567353074197962400650678121899371264880700480810437365187390296145377401 * 3882462795611928054646681 := rfl
  have hBridge15 : (q11EdgeS001G007082P03LogP5 * (q11EdgeS001G007082P03LogY ^ 2)) = N3.frac (20394927304408609084870791685258301978898848219061008205366175771506351807353718577382544120371784427876205339110393909170691973933387601) (3424867830976962668188817835056000520319600385053924772235697207860723170306795765533989920847950775107414341382575327441205631767033191096457056081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3424867830976962668188817835056000520319600385053924772235697207860723170306795765533989920847950775107414341382575327441205631767033191096457056081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3424867830976962668188817835056000520319600385053924772235697207860723170306795765533989920847950775107414341382575327441205631767033191096457056081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20394927304408609084870791685258301978898848219061008205366175771506351807353718577382544120371784427876205339110393909170691973933387601 : Int) * 3424867830976962668188817835056000520319600385053924772235697207860723170306795765533989920847950775107414341382575327441205631767033191096457056081 = (20394927304408609084870791685258301978898848219061008205366175771506351807353718577382544120371784427876205339110393909170691973933387601 : Int) * 3424867830976962668188817835056000520319600385053924772235697207860723170306795765533989920847950775107414341382575327441205631767033191096457056081 := rfl
  have hBridge19 : (q11EdgeS001G007082P03LogP5 * (q11EdgeS001G007082P03LogY ^ 2)) = q11EdgeS001G007082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P03LogY ^ 2) 5 q11EdgeS001G007082P03LogP5 q11EdgeS001G007082P03LogP6 q11EdgeS001G007082P03LogP5_exact hBridge19
def q11EdgeS001G007082P03LogPositive : QI := ⟨((1267937996245 : Rat) / 1099511627776), ((633968998125 : Rat) / 549755813888)⟩
theorem q11EdgeS001G007082P03LogPositive_exact : logPos q11EdgeS001G007082P03LogArgument q11EdgeS001G007082P03LogK = q11EdgeS001G007082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G007082P03LogArgument q11EdgeS001G007082P03LogK q11EdgeS001G007082P03LogDown q11EdgeS001G007082P03LogUp q11EdgeS001G007082P03LogY q11EdgeS001G007082P03LogH0 q11EdgeS001G007082P03LogP6 q11EdgeS001G007082P03LogPositive
    q11EdgeS001G007082P03LogDown_exact q11EdgeS001G007082P03LogUp_exact q11EdgeS001G007082P03LogY_exact q11EdgeS001G007082P03LogH0_exact q11EdgeS001G007082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P03LogDown = N3.frac (870884980933) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G007082P03LogUp = N3.frac (435442490467) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G007082P03LogY = N3.frac (-228626646843) (1970396608709) := rfl
  have hBridge7 : q11EdgeS001G007082P03LogH0 = N3.frac (48737097049655530164069015336419712931344829725413791636340569525103170122154157794580579967890877334404939615574505582794996) (48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055) := rfl
  have hBridge8 : q11EdgeS001G007082P03LogP6 = N3.frac (20394927304408609084870791685258301978898848219061008205366175771506351807353718577382544120371784427876205339110393909170691973933387601) (3424867830976962668188817835056000520319600385053924772235697207860723170306795765533989920847950775107414341382575327441205631767033191096457056081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (870884980933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870884980932 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G007082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1970396608709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1970396608708 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-228626646843 : Int) * 1 < (0 : Int) * 1970396608709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228626646842 rfl
  have hBridge16 : q11EdgeS001G007082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G007082P03LogY) = N3.frac (228626646843) (1970396608709) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-228626646843) (1970396608709))
  have hInt18 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-228626646843 : Int) * (48737097049655530164069015336419712931344829725413791636340569525103170122154157794580579967890877334404939615574505582794996 : Int) * (95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995 : Int) = (-11142599075324612129622540617198380544378014690686147602483222473689250698657487804505669995625107891894431343044692670432003447359597628 : Int) * 1970396608709 * 48517588092957803463642035690110728456693046246389791204419080887932035787296704465419568438526444574055085306466287995757055 := rfl
  have hBridge22 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogH0) = N3.frac (-11142599075324612129622540617198380544378014690686147602483222473689250698657487804505669995625107891894431343044692670432003447359597628) (95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11142599075324612129622540617198380544378014690686147602483222473689250698657487804505669995625107891894431343044692670432003447359597628 : Int) * (95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995 : Int) = (-22285198150649224259245081234396761088756029381372295204966444947378501397314975609011339991250215783788862686089385340864006894719195256 : Int) * 1 * 95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogH0)) = N3.frac (-22285198150649224259245081234396761088756029381372295204966444947378501397314975609011339991250215783788862686089385340864006894719195256) (95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3424867830976962668188817835056000520319600385053924772235697207860723170306795765533989920847950775107414341382575327441205631767033191096457056081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6748347959433555859704542697470118760338680043532343941303623018398949191572769423504455246508589544903817153461937223534886803420074038882701316607056226009429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228626646843 : Int) * (20394927304408609084870791685258301978898848219061008205366175771506351807353718577382544120371784427876205339110393909170691973933387601 : Int) * (6748347959433555859704542697470118760338680043532343941303623018398949191572769423504455246508589544903817153461937223534886803420074038882701316607056226009429 : Int) = (4662823842213685026215595904911370615763555009798720624039777885609645756791173387574047281921106040253780002587743084062586012930403168660461993643 : Int) * 1970396608709 * 3424867830976962668188817835056000520319600385053924772235697207860723170306795765533989920847950775107414341382575327441205631767033191096457056081 := rfl
  have hBridge32 : ((-q11EdgeS001G007082P03LogY) * q11EdgeS001G007082P03LogP6) = N3.frac (4662823842213685026215595904911370615763555009798720624039777885609645756791173387574047281921106040253780002587743084062586012930403168660461993643) (6748347959433555859704542697470118760338680043532343941303623018398949191572769423504455246508589544903817153461937223534886803420074038882701316607056226009429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1970396608709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-228626646843 : Int) * (-228626646843 : Int) * (3882462795611928054646681 : Int) = (52270143646673841866649 : Int) * 1970396608709 * 1970396608709 := rfl
  have hBridge37 : (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) = N3.frac (52270143646673841866649) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G007082P03LogY ^ 2) = (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogY) := pow_two q11EdgeS001G007082P03LogY
  have hBridge39 : (q11EdgeS001G007082P03LogY ^ 2) = N3.frac (52270143646673841866649) (3882462795611928054646681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3882462795611928054646681 - (52270143646673841866649 : Int) * 1) * (3882462795611928054646681 : Int) = (3830192651965254212780032 : Int) * 1 * 3882462795611928054646681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G007082P03LogY ^ 2)) = N3.frac (3830192651965254212780032) (3882462795611928054646681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6748347959433555859704542697470118760338680043532343941303623018398949191572769423504455246508589544903817153461937223534886803420074038882701316607056226009429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3882462795611928054646681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6657494000030260617481752469999835604534095825089203065168813249038390122658519047495214142061690270301903639651140072691339862270499110855560750412186557349888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3830192651965254212780032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4662823842213685026215595904911370615763555009798720624039777885609645756791173387574047281921106040253780002587743084062586012930403168660461993643 : Int) * 3882462795611928054646681 * (6657494000030260617481752469999835604534095825089203065168813249038390122658519047495214142061690270301903639651140072691339862270499110855560750412186557349888 : Int) = (4662823842213685026215595904911370615763555009798720624039777885609645756791173387574047281921106040253780002587743084062586012930403168660461993643 : Int) * 6748347959433555859704542697470118760338680043532343941303623018398949191572769423504455246508589544903817153461937223534886803420074038882701316607056226009429 * (3830192651965254212780032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G007082P03LogY) * q11EdgeS001G007082P03LogP6) / ((1 : Rat) - (q11EdgeS001G007082P03LogY ^ 2))) = N3.frac (4662823842213685026215595904911370615763555009798720624039777885609645756791173387574047281921106040253780002587743084062586012930403168660461993643) (6657494000030260617481752469999835604534095825089203065168813249038390122658519047495214142061690270301903639651140072691339862270499110855560750412186557349888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6657494000030260617481752469999835604534095825089203065168813249038390122658519047495214142061690270301903639651140072691339862270499110855560750412186557349888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3328747000015130308740876234999917802267047912544601532584406624519195061329259523747607071030845135150951819825570036345669931135249555427780375206093278674944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4662823842213685026215595904911370615763555009798720624039777885609645756791173387574047281921106040253780002587743084062586012930403168660461993643 : Int) * (3328747000015130308740876234999917802267047912544601532584406624519195061329259523747607071030845135150951819825570036345669931135249555427780375206093278674944 : Int) = (4662823842213685026215595904911370615763555009798720624039777885609645756791173387574047281921106040253780002587743084062586012930403168660461993643 : Int) * 1 * 6657494000030260617481752469999835604534095825089203065168813249038390122658519047495214142061690270301903639651140072691339862270499110855560750412186557349888 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G007082P03LogY) * q11EdgeS001G007082P03LogP6) / ((1 : Rat) - (q11EdgeS001G007082P03LogY ^ 2)))) = N3.frac (4662823842213685026215595904911370615763555009798720624039777885609645756791173387574047281921106040253780002587743084062586012930403168660461993643) (3328747000015130308740876234999917802267047912544601532584406624519195061329259523747607071030845135150951819825570036345669931135249555427780375206093278674944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G007082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G007082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G007082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G007082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((435442490467 : Int) * 1099511627776 - (870884980933 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G007082P03LogUp - q11EdgeS001G007082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870884980933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (870884980933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (870884980933 : Int) = (1 : Int) * 1099511627776 * (870884980933 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G007082P03LogUp - q11EdgeS001G007082P03LogDown) / q11EdgeS001G007082P03LogDown) = N3.frac (1) (870884980933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3328747000015130308740876234999917802267047912544601532584406624519195061329259523747607071030845135150951819825570036345669931135249555427780375206093278674944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22285198150649224259245081234396761088756029381372295204966444947378501397314975609011339991250215783788862686089385340864006894719195256 : Int) * 3328747000015130308740876234999917802267047912544601532584406624519195061329259523747607071030845135150951819825570036345669931135249555427780375206093278674944 - (4662823842213685026215595904911370615763555009798720624039777885609645756791173387574047281921106040253780002587743084062586012930403168660461993643 : Int) * 95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995) * (16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720 : Int) = (-3879845554759965529854858010881104935866702061896121363022399127490975082374987025469373899182181006127739815800071309393950367514972301823508400398121472964951 : Int) * 95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995 * 3328747000015130308740876234999917802267047912544601532584406624519195061329259523747607071030845135150951819825570036345669931135249555427780375206093278674944 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P03LogY) * q11EdgeS001G007082P03LogP6) / ((1 : Rat) - (q11EdgeS001G007082P03LogY ^ 2))))) = N3.frac (-3879845554759965529854858010881104935866702061896121363022399127490975082374987025469373899182181006127739815800071309393950367514972301823508400398121472964951) (16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G007082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1587270259864392427797735326290091420300983387253094450275615036258313685097341310380748305812285010886646184838089960263094869201302316392793834307715072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3879845554759965529854858010881104935866702061896121363022399127490975082374987025469373899182181006127739815800071309393950367514972301823508400398121472964951 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720) * (1587270259864392427797735326290091420300983387253094450275615036258313685097341310380748305812285010886646184838089960263094869201302316392793834307715072000000000000000000000 : Int) = (1830412905103556868310131603565773500794661178660920913396139633165025119236516766832971571402759359965830634118140918159858350940394671741818633158830167413990713433576131673 : Int) * 16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P03LogY) * q11EdgeS001G007082P03LogP6) / ((1 : Rat) - (q11EdgeS001G007082P03LogY ^ 2))))) + ((q11EdgeS001G007082P03LogK : Rat) * L2.lo)) = N3.frac (1830412905103556868310131603565773500794661178660920913396139633165025119236516766832971571402759359965830634118140918159858350940394671741818633158830167413990713433576131673) (1587270259864392427797735326290091420300983387253094450275615036258313685097341310380748305812285010886646184838089960263094869201302316392793834307715072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3328747000015130308740876234999917802267047912544601532584406624519195061329259523747607071030845135150951819825570036345669931135249555427780375206093278674944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22285198150649224259245081234396761088756029381372295204966444947378501397314975609011339991250215783788862686089385340864006894719195256 : Int) * 3328747000015130308740876234999917802267047912544601532584406624519195061329259523747607071030845135150951819825570036345669931135249555427780375206093278674944 + (4662823842213685026215595904911370615763555009798720624039777885609645756791173387574047281921106040253780002587743084062586012930403168660461993643 : Int) * 95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995) * (16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720 : Int) = (-3879845554713337291432721160618948976817588355738485812924411921250577303518890567901462165306440533308528755397533509368072936674346441694204368711516853028521 : Int) * 95598891041104214589798001105731321799765559696868946623705953555992039799367849341434534414078836929933394096016869815475417753061191995 * 3328747000015130308740876234999917802267047912544601532584406624519195061329259523747607071030845135150951819825570036345669931135249555427780375206093278674944 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P03LogY) * q11EdgeS001G007082P03LogP6) / ((1 : Rat) - (q11EdgeS001G007082P03LogY ^ 2))))) = N3.frac (-3879845554713337291432721160618948976817588355738485812924411921250577303518890567901462165306440533308528755397533509368072936674346441694204368711516853028521) (16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870884980933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3879845554713337291432721160618948976817588355738485812924411921250577303518890567901462165306440533308528755397533509368072936674346441694204368711516853028521 : Int) * 870884980933 + (1 : Int) * 16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720) * (16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720 : Int) = (-3879845554694226001923232986381115738941444047826673393928504998226435959456357647312680070672767621574607934960365522349568933661842867634389474235633705600681 : Int) * 16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720 * 870884980933 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P03LogY) * q11EdgeS001G007082P03LogP6) / ((1 : Rat) - (q11EdgeS001G007082P03LogY ^ 2))))) + ((q11EdgeS001G007082P03LogUp - q11EdgeS001G007082P03LogDown) / q11EdgeS001G007082P03LogDown)) = N3.frac (-3879845554694226001923232986381115738941444047826673393928504998226435959456357647312680070672767621574607934960365522349568933661842867634389474235633705600681) (16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G007082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1587270259864392427797735326290091420300983387253094450275615036258313685097341310380748305812285010886646184838089960263094869201302316392793834307715072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3879845554694226001923232986381115738941444047826673393928504998226435959456357647312680070672767621574607934960365522349568933661842867634389474235633705600681 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720) * (1587270259864392427797735326290091420300983387253094450275615036258313685097341310380748305812285010886646184838089960263094869201302316392793834307715072000000000000000000000 : Int) = (1830412905109826278249412351408575596209077184407709619900633786034248250248906278361166550033083340277282350688996463050823903466047093173605706816232231062076098160297030567 : Int) * 16643735000075651543704381174999589011335239562723007662922033122595975306646297618738035355154225675754759099127850181728349655676247777138901876030466393374720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P03LogY) * q11EdgeS001G007082P03LogP6) / ((1 : Rat) - (q11EdgeS001G007082P03LogY ^ 2))))) + ((q11EdgeS001G007082P03LogUp - q11EdgeS001G007082P03LogDown) / q11EdgeS001G007082P03LogDown)) + ((q11EdgeS001G007082P03LogK : Rat) * L2.hi)) = N3.frac (1830412905109826278249412351408575596209077184407709619900633786034248250248906278361166550033083340277282350688996463050823903466047093173605706816232231062076098160297030567) (1587270259864392427797735326290091420300983387253094450275615036258313685097341310380748305812285010886646184838089960263094869201302316392793834307715072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1587270259864392427797735326290091420300983387253094450275615036258313685097341310380748305812285010886646184838089960263094869201302316392793834307715072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1267937996245 : Int) * 1587270259864392427797735326290091420300983387253094450275615036258313685097341310380748305812285010886646184838089960263094869201302316392793834307715072000000000000000000000 ≤ (1830412905103556868310131603565773500794661178660920913396139633165025119236516766832971571402759359965830634118140918159858350940394671741818633158830167413990713433576131673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 870649796846302064274962684968951243142457489197095317505007578686181779808595884873411765588193827281719247856872546620783287168163925517980985225617163498842588601540149248 rfl
  have hInt115 : (1830412905103556868310131603565773500794661178660920913396139633165025119236516766832971571402759359965830634118140918159858350940394671741818633158830167413990713433576131673 : Int) * 1099511627776 < ((1267937996245 : Int)+1) * 1587270259864392427797735326290091420300983387253094450275615036258313685097341310380748305812285010886646184838089960263094869201302316392793834307715072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716620463018090363522772641321140177158525898055999132770607457572131905288745425507336540224091183604926936981217413642311582033138390874812849082097908501157411398459850751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P03LogY) * q11EdgeS001G007082P03LogP6) / ((1 : Rat) - (q11EdgeS001G007082P03LogY ^ 2))))) + ((q11EdgeS001G007082P03LogK : Rat) * L2.lo))) = N3.frac (1267937996245) 1099511627776 := root129_rdn_cert (1267937996245 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1587270259864392427797735326290091420300983387253094450275615036258313685097341310380748305812285010886646184838089960263094869201302316392793834307715072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1267937996250 : Int)-1) * 1587270259864392427797735326290091420300983387253094450275615036258313685097341310380748305812285010886646184838089960263094869201302316392793834307715072000000000000000000000 < (1830412905109826278249412351408575596209077184407709619900633786034248250248906278361166550033083340277282350688996463050823903466047093173605706816232231062076098160297030567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1414857884922340736381953873936793337018345113674602597116253065636625683134408916287473088830706124185907512525487799391725695223108565632558401002675062210947054381398228991 rfl
  have hInt119 : (1830412905109826278249412351408575596209077184407709619900633786034248250248906278361166550033083340277282350688996463050823903466047093173605706816232231062076098160297030567 : Int) * 1099511627776 ≤ (1267937996250 : Int) * 1587270259864392427797735326290091420300983387253094450275615036258313685097341310380748305812285010886646184838089960263094869201302316392793834307715072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172412374942051691415781452353298083282638273578491853159361970621688001962932394093275216981578886700738672312602160871369173978193750760235433305040009789052945618601771008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P03LogY) * q11EdgeS001G007082P03LogP6) / ((1 : Rat) - (q11EdgeS001G007082P03LogY ^ 2))))) + ((q11EdgeS001G007082P03LogUp - q11EdgeS001G007082P03LogDown) / q11EdgeS001G007082P03LogDown)) + ((q11EdgeS001G007082P03LogK : Rat) * L2.hi))) = N3.frac (1267937996250) 1099511627776 := root129_rup_cert (1267937996250 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G007082P03LogPositive.lo = N3.frac (1267937996245) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G007082P03LogPositive.hi = N3.frac (633968998125) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1267937996245 : Int) * 1099511627776 = (1267937996245 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G007082P03LogY) * q11EdgeS001G007082P03LogP6) / ((1 : Rat) - (q11EdgeS001G007082P03LogY ^ 2))))) + ((q11EdgeS001G007082P03LogK : Rat) * L2.lo))) = q11EdgeS001G007082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1267937996250 : Int) * 549755813888 = (633968998125 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G007082P03LogY * q11EdgeS001G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G007082P03LogY) * q11EdgeS001G007082P03LogP6) / ((1 : Rat) - (q11EdgeS001G007082P03LogY ^ 2))))) + ((q11EdgeS001G007082P03LogUp - q11EdgeS001G007082P03LogDown) / q11EdgeS001G007082P03LogDown)) + ((q11EdgeS001G007082P03LogK : Rat) * L2.hi))) = q11EdgeS001G007082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G007082P03LogValue : QI := ⟨((1267937996245 : Rat) / 1099511627776), ((633968998125 : Rat) / 549755813888)⟩
theorem q11EdgeS001G007082P03LogValue_exact : logI q11EdgeS001G007082P03LogArgument = q11EdgeS001G007082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G007082P03LogArgument q11EdgeS001G007082P03LogK q11EdgeS001G007082P03LogPositive q11EdgeS001G007082P03LogValue q11EdgeS001G007082P03LogK_exact q11EdgeS001G007082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P03LogArgument = N3.frac (4963569640451234351709172932751103603283841) (1566654223701287683032462515001793876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566654223701287683032462515001793876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566654223701287683032462515001793876562499 rfl
  have hInt7 : (0 : Int) * 1566654223701287683032462515001793876562500 < (4963569640451234351709172932751103603283841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4963569640451234351709172932751103603283840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G007082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P03LogPositive.lo = N3.frac (1267937996245) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G007082P03LogPositive.hi = N3.frac (633968998125) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G007082P03LogValue.lo = N3.frac (1267937996245) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G007082P03LogValue.hi = N3.frac (633968998125) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1267937996245 : Int) * 1099511627776 = (1267937996245 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G007082P03LogPositive.lo = q11EdgeS001G007082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (633968998125 : Int) * 549755813888 = (633968998125 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G007082P03LogPositive.hi = q11EdgeS001G007082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G007082P03AtanMagnitude : Rat := ((2225462713375001361471 : Rat) / 104332889487500000000)
def q11EdgeS001G007082P03AtanReduced : Rat := ((104332889487500000000 : Rat) / 2225462713375001361471)
def q11EdgeS001G007082P03AtanRatio : Rat := ((104332889487500000000 : Rat) / 2225462713375001361471)
def q11EdgeS001G007082P03AtanDown : Rat := ((25773342429 : Rat) / 549755813888)
def q11EdgeS001G007082P03AtanUp : Rat := ((51546684859 : Rat) / 1099511627776)
def q11EdgeS001G007082P03AtanIndex : Nat := 0
theorem q11EdgeS001G007082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G007082P03AtanArgument = q11EdgeS001G007082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G007082P03AtanArgument = N3.frac (2225462713375001361471) (104332889487500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (104332889487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104332889487499999999 rfl
  have hInt5 : (0 : Int) * 104332889487500000000 ≤ (2225462713375001361471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225462713375001361471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G007082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G007082P03AtanMagnitude = N3.frac (2225462713375001361471) (104332889487500000000) := rfl
  have hInt8 : (104332889487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104332889487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2225462713375001361471 : Int) * 104332889487500000000 = (2225462713375001361471 : Int) * 104332889487500000000 := rfl
  have hBridge11 : q11EdgeS001G007082P03AtanArgument = q11EdgeS001G007082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G007082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G007082P03AtanMagnitude = q11EdgeS001G007082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G007082P03AtanMagnitude = N3.frac (2225462713375001361471) (104332889487500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (104332889487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104332889487499999999 rfl
  have hInt5 : (1 : Int) * 104332889487500000000 < (2225462713375001361471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2121129823887501361470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G007082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (104332889487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2225462713375001361471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2225462713375001361471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 104332889487500000000 * (2225462713375001361471 : Int) = (104332889487500000000 : Int) * 1 * (2225462713375001361471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G007082P03AtanMagnitude) = N3.frac (104332889487500000000) (2225462713375001361471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G007082P03AtanReduced = N3.frac (104332889487500000000) (2225462713375001361471) := rfl
  have hInt14 : (2225462713375001361471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2225462713375001361471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (104332889487500000000 : Int) * 2225462713375001361471 = (104332889487500000000 : Int) * 2225462713375001361471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G007082P03AtanMagnitude) = q11EdgeS001G007082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G007082P03AtanIndex_exact : atIdx q11EdgeS001G007082P03AtanReduced = q11EdgeS001G007082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G007082P03AtanReduced = N3.frac (104332889487500000000) (2225462713375001361471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2225462713375001361471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225462713375001361470 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (104332889487500000000 : Int) * 8 < (1 : Int) * 2225462713375001361471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390799597475001361470 rfl
  have hBridge13 : q11EdgeS001G007082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G007082P03AtanIndex]
theorem q11EdgeS001G007082P03AtanRatio_exact : (q11EdgeS001G007082P03AtanReduced - (q11EdgeS001G007082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G007082P03AtanReduced * ((q11EdgeS001G007082P03AtanIndex : Rat) / 4)) = q11EdgeS001G007082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G007082P03AtanReduced = N3.frac (104332889487500000000) (2225462713375001361471) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G007082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G007082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G007082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G007082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2225462713375001361471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2225462713375001361471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((104332889487500000000 : Int) * 1 - (0 : Int) * 2225462713375001361471) * (2225462713375001361471 : Int) = (104332889487500000000 : Int) * 2225462713375001361471 * 1 := rfl
  have hBridge16 : (q11EdgeS001G007082P03AtanReduced - ((q11EdgeS001G007082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (104332889487500000000) (2225462713375001361471) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2225462713375001361471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104332889487500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2225462713375001361471 * 1 := rfl
  have hBridge22 : (q11EdgeS001G007082P03AtanReduced * ((q11EdgeS001G007082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G007082P03AtanReduced * ((q11EdgeS001G007082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2225462713375001361471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2225462713375001361471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (104332889487500000000 : Int) * 1 * (2225462713375001361471 : Int) = (104332889487500000000 : Int) * 2225462713375001361471 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P03AtanReduced - ((q11EdgeS001G007082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P03AtanReduced * ((q11EdgeS001G007082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (104332889487500000000) (2225462713375001361471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G007082P03AtanRatio = N3.frac (104332889487500000000) (2225462713375001361471) := rfl
  have hInt35 : (2225462713375001361471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2225462713375001361471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (104332889487500000000 : Int) * 2225462713375001361471 = (104332889487500000000 : Int) * 2225462713375001361471 := rfl
  have hBridge38 : ((q11EdgeS001G007082P03AtanReduced - ((q11EdgeS001G007082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G007082P03AtanReduced * ((q11EdgeS001G007082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G007082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G007082P03AtanDown_exact : rdn q11EdgeS001G007082P03AtanRatio = q11EdgeS001G007082P03AtanDown := by
  have hBridge1 : q11EdgeS001G007082P03AtanRatio = N3.frac (104332889487500000000) (2225462713375001361471) := rfl
  have hInt2 : 0 < (2225462713375001361471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51546684858 : Int) * 2225462713375001361471 ≤ (104332889487500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1403866649733419693882 rfl
  have hInt4 : (104332889487500000000 : Int) * 1099511627776 < ((51546684858 : Int)+1) * 2225462713375001361471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821596063641581667588 rfl
  have hBridge5 : (rdn q11EdgeS001G007082P03AtanRatio) = N3.frac (51546684858) 1099511627776 := root129_rdn_cert (51546684858 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51546684858 : Int) * 549755813888 = (25773342429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G007082P03AtanRatio) = q11EdgeS001G007082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G007082P03AtanUp_exact : rup q11EdgeS001G007082P03AtanRatio = q11EdgeS001G007082P03AtanUp := by
  have hBridge1 : q11EdgeS001G007082P03AtanRatio = N3.frac (104332889487500000000) (2225462713375001361471) := rfl
  have hInt2 : 0 < (2225462713375001361471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51546684859 : Int)-1) * 2225462713375001361471 < (104332889487500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1403866649733419693881 rfl
  have hInt4 : (104332889487500000000 : Int) * 1099511627776 ≤ (51546684859 : Int) * 2225462713375001361471 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 821596063641581667589 rfl
  have hBridge5 : (rup q11EdgeS001G007082P03AtanRatio) = N3.frac (51546684859) 1099511627776 := root129_rup_cert (51546684859 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G007082P03AtanUp = N3.frac (51546684859) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51546684859 : Int) * 1099511627776 = (51546684859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G007082P03AtanRatio) = q11EdgeS001G007082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G007082P03AtanH0 : Rat := ((970155090804482488476263147073320656130755578693048452425137716919043303437884954986751634152304622201013294498255435173 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G007082P03AtanH1 : Rat := ((3208094731313130667188910764108847190513780135390689822200703251487698281178535889285141886602761 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G007082P03AtanH2 : Rat := ((2122406359630519589315523692928232986800903667873135034436206334056376213 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G007082P03AtanH3 : Rat := ((1003067835397355755379136717710879605215626247351 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G007082P03AtanH4 : Rat := ((3318567617320567805861615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G007082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G007082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G007082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G007082P03AtanP1 : Rat := ((664265179962491620041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G007082P03AtanP2 : Rat := ((441248229310601378471459823327148712841681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G007082P03AtanP3 : Rat := ((293105834451137394337374387274679960931789835486216446439728921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G007082P03AtanP4 : Rat := ((194699999869741057447453964483885540138414832316669106481895782878894654838170905761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G007082P03AtanP5 : Rat := ((129332430452170638505591850169920285442418883331324412035140771900089899318254119990489429990137229956201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G007082P03AtanP6 : Rat := ((85911030189297560635210942874283753932712590392365226306889143438245826454340827971336928903375450275113852537431055963824241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G007082P03AtanH6_exact : hsum (-q11EdgeS001G007082P03AtanDown ^ 2) 6 0 = q11EdgeS001G007082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge8 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (-664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G007082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G007082P03AtanH5_exact : hsum (-q11EdgeS001G007082P03AtanDown ^ 2) 5 1 = q11EdgeS001G007082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge8 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (-664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-664265179962491620041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH6)) = q11EdgeS001G007082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P03AtanDown ^ 2) 5 0 q11EdgeS001G007082P03AtanH6 q11EdgeS001G007082P03AtanH5 q11EdgeS001G007082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c95f314250a6b88b : q11EdgeS001G007082P03AtanH4 = N3.frac (3318567617320567805861615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanH4_exact : hsum (-q11EdgeS001G007082P03AtanDown ^ 2) 4 2 = q11EdgeS001G007082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge8 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (-664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P03AtanH4 = N3.frac (3318567617320567805861615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c95f314250a6b88b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-664265179962491620041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-664265179962491620041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH5) = N3.frac (-664265179962491620041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-664265179962491620041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318567617320567805861615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH5)) = N3.frac (3318567617320567805861615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318567617320567805861615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318567617320567805861615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH5)) = q11EdgeS001G007082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P03AtanDown ^ 2) 4 1 q11EdgeS001G007082P03AtanH5 q11EdgeS001G007082P03AtanH4 q11EdgeS001G007082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a0882e8b9ff95202 : q11EdgeS001G007082P03AtanH3 = N3.frac (1003067835397355755379136717710879605215626247351) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanH3_exact : hsum (-q11EdgeS001G007082P03AtanDown ^ 2) 3 3 = q11EdgeS001G007082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge8 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (-664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P03AtanH3 = N3.frac (1003067835397355755379136717710879605215626247351) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a0882e8b9ff95202
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P03AtanH4 = N3.frac (3318567617320567805861615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c95f314250a6b88b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-664265179962491620041 : Int) * (3318567617320567805861615 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-244934323948571555128086397366424399689625135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH4) = N3.frac (-244934323948571555128086397366424399689625135) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-244934323948571555128086397366424399689625135 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003067835397355755379136717710879605215626247351 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH4)) = N3.frac (1003067835397355755379136717710879605215626247351) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003067835397355755379136717710879605215626247351 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003067835397355755379136717710879605215626247351 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH4)) = q11EdgeS001G007082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P03AtanDown ^ 2) 3 2 q11EdgeS001G007082P03AtanH4 q11EdgeS001G007082P03AtanH3 q11EdgeS001G007082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_312fdfc5ec373f1a : q11EdgeS001G007082P03AtanH2 = N3.frac (2122406359630519589315523692928232986800903667873135034436206334056376213) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanH2_exact : hsum (-q11EdgeS001G007082P03AtanDown ^ 2) 2 4 = q11EdgeS001G007082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge8 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (-664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P03AtanH2 = N3.frac (2122406359630519589315523692928232986800903667873135034436206334056376213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_312fdfc5ec373f1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P03AtanH3 = N3.frac (1003067835397355755379136717710879605215626247351) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a0882e8b9ff95202
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-664265179962491620041 : Int) * (1003067835397355755379136717710879605215626247351 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-666303036194811442876222530618170510807579111068804910770225374761391 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH3) = N3.frac (-666303036194811442876222530618170510807579111068804910770225374761391) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-666303036194811442876222530618170510807579111068804910770225374761391 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2122406359630519589315523692928232986800903667873135034436206334056376213 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH3)) = N3.frac (2122406359630519589315523692928232986800903667873135034436206334056376213) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2122406359630519589315523692928232986800903667873135034436206334056376213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2122406359630519589315523692928232986800903667873135034436206334056376213 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH3)) = q11EdgeS001G007082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P03AtanDown ^ 2) 2 3 q11EdgeS001G007082P03AtanH3 q11EdgeS001G007082P03AtanH2 q11EdgeS001G007082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee941c8309fbdc33 : q11EdgeS001G007082P03AtanH1 = N3.frac (3208094731313130667188910764108847190513780135390689822200703251487698281178535889285141886602761) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanH1_exact : hsum (-q11EdgeS001G007082P03AtanDown ^ 2) 1 5 = q11EdgeS001G007082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge8 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (-664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P03AtanH1 = N3.frac (3208094731313130667188910764108847190513780135390689822200703251487698281178535889285141886602761) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ee941c8309fbdc33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P03AtanH2 = N3.frac (2122406359630519589315523692928232986800903667873135034436206334056376213) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_312fdfc5ec373f1a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-664265179962491620041 : Int) * (2122406359630519589315523692928232986800903667873135034436206334056376213 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-1409840642433503804325782895068598112647820894915002534154930508728951098751854299276146484733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH2) = N3.frac (-1409840642433503804325782895068598112647820894915002534154930508728951098751854299276146484733) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-1409840642433503804325782895068598112647820894915002534154930508728951098751854299276146484733 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3208094731313130667188910764108847190513780135390689822200703251487698281178535889285141886602761 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH2)) = N3.frac (3208094731313130667188910764108847190513780135390689822200703251487698281178535889285141886602761) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3208094731313130667188910764108847190513780135390689822200703251487698281178535889285141886602761 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3208094731313130667188910764108847190513780135390689822200703251487698281178535889285141886602761 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH2)) = q11EdgeS001G007082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P03AtanDown ^ 2) 1 4 q11EdgeS001G007082P03AtanH2 q11EdgeS001G007082P03AtanH1 q11EdgeS001G007082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4c733b4425229a06 : q11EdgeS001G007082P03AtanH0 = N3.frac (970155090804482488476263147073320656130755578693048452425137716919043303437884954986751634152304622201013294498255435173) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanH0_exact : hsum (-q11EdgeS001G007082P03AtanDown ^ 2) 0 6 = q11EdgeS001G007082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge8 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (-664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G007082P03AtanH0 = N3.frac (970155090804482488476263147073320656130755578693048452425137716919043303437884954986751634152304622201013294498255435173) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4c733b4425229a06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G007082P03AtanH1 = N3.frac (3208094731313130667188910764108847190513780135390689822200703251487698281178535889285141886602761) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ee941c8309fbdc33
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-664265179962491620041 : Int) * (3208094731313130667188910764108847190513780135390689822200703251487698281178535889285141886602761 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-710341874677479314292400994217988026409196931220153473108232561571281011806314478495886368059699188462019182904511067 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH1) = N3.frac (-710341874677479314292400994217988026409196931220153473108232561571281011806314478495886368059699188462019182904511067) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-710341874677479314292400994217988026409196931220153473108232561571281011806314478495886368059699188462019182904511067 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970155090804482488476263147073320656130755578693048452425137716919043303437884954986751634152304622201013294498255435173 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH1)) = N3.frac (970155090804482488476263147073320656130755578693048452425137716919043303437884954986751634152304622201013294498255435173) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970155090804482488476263147073320656130755578693048452425137716919043303437884954986751634152304622201013294498255435173 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970155090804482488476263147073320656130755578693048452425137716919043303437884954986751634152304622201013294498255435173 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G007082P03AtanDown ^ 2)) * q11EdgeS001G007082P03AtanH1)) = q11EdgeS001G007082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G007082P03AtanDown ^ 2) 0 5 q11EdgeS001G007082P03AtanH1 q11EdgeS001G007082P03AtanH0 q11EdgeS001G007082P03AtanH1_exact hBridge33
theorem q11EdgeS001G007082P03AtanP0_exact : (q11EdgeS001G007082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G007082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G007082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G007082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca5134e4da2e2e41 : q11EdgeS001G007082P03AtanP1 = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanP1_exact : (q11EdgeS001G007082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G007082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G007082P03AtanP1 = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca5134e4da2e2e41
  have hBridge2 : q11EdgeS001G007082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge10 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (664265179962491620041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P03AtanP0 * (q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (664265179962491620041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (664265179962491620041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P03AtanP0 * (q11EdgeS001G007082P03AtanDown ^ 2)) = q11EdgeS001G007082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P03AtanDown ^ 2) 0 q11EdgeS001G007082P03AtanP0 q11EdgeS001G007082P03AtanP1 q11EdgeS001G007082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_54783f6aa94fb92f : q11EdgeS001G007082P03AtanP2 = N3.frac (441248229310601378471459823327148712841681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanP2_exact : (q11EdgeS001G007082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G007082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G007082P03AtanP2 = N3.frac (441248229310601378471459823327148712841681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_54783f6aa94fb92f
  have hBridge2 : q11EdgeS001G007082P03AtanP1 = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca5134e4da2e2e41
  have hBridge3 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge10 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (664265179962491620041 : Int) * (664265179962491620041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (441248229310601378471459823327148712841681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P03AtanP1 * (q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (441248229310601378471459823327148712841681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441248229310601378471459823327148712841681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (441248229310601378471459823327148712841681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P03AtanP1 * (q11EdgeS001G007082P03AtanDown ^ 2)) = q11EdgeS001G007082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P03AtanDown ^ 2) 1 q11EdgeS001G007082P03AtanP1 q11EdgeS001G007082P03AtanP2 q11EdgeS001G007082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_85458b9957e99d4f : q11EdgeS001G007082P03AtanP3 = N3.frac (293105834451137394337374387274679960931789835486216446439728921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanP3_exact : (q11EdgeS001G007082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G007082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G007082P03AtanP3 = N3.frac (293105834451137394337374387274679960931789835486216446439728921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_85458b9957e99d4f
  have hBridge2 : q11EdgeS001G007082P03AtanP2 = N3.frac (441248229310601378471459823327148712841681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_54783f6aa94fb92f
  have hBridge3 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge10 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (441248229310601378471459823327148712841681 : Int) * (664265179962491620041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (293105834451137394337374387274679960931789835486216446439728921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P03AtanP2 * (q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (293105834451137394337374387274679960931789835486216446439728921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (293105834451137394337374387274679960931789835486216446439728921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (293105834451137394337374387274679960931789835486216446439728921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P03AtanP2 * (q11EdgeS001G007082P03AtanDown ^ 2)) = q11EdgeS001G007082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P03AtanDown ^ 2) 2 q11EdgeS001G007082P03AtanP2 q11EdgeS001G007082P03AtanP3 q11EdgeS001G007082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ab4b05cfd8fd0b22 : q11EdgeS001G007082P03AtanP4 = N3.frac (194699999869741057447453964483885540138414832316669106481895782878894654838170905761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanP4_exact : (q11EdgeS001G007082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G007082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G007082P03AtanP4 = N3.frac (194699999869741057447453964483885540138414832316669106481895782878894654838170905761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ab4b05cfd8fd0b22
  have hBridge2 : q11EdgeS001G007082P03AtanP3 = N3.frac (293105834451137394337374387274679960931789835486216446439728921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_85458b9957e99d4f
  have hBridge3 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge10 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (293105834451137394337374387274679960931789835486216446439728921 : Int) * (664265179962491620041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (194699999869741057447453964483885540138414832316669106481895782878894654838170905761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P03AtanP3 * (q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (194699999869741057447453964483885540138414832316669106481895782878894654838170905761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194699999869741057447453964483885540138414832316669106481895782878894654838170905761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (194699999869741057447453964483885540138414832316669106481895782878894654838170905761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P03AtanP3 * (q11EdgeS001G007082P03AtanDown ^ 2)) = q11EdgeS001G007082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P03AtanDown ^ 2) 3 q11EdgeS001G007082P03AtanP3 q11EdgeS001G007082P03AtanP4 q11EdgeS001G007082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_681a6e2c666f0d48 : q11EdgeS001G007082P03AtanP5 = N3.frac (129332430452170638505591850169920285442418883331324412035140771900089899318254119990489429990137229956201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanP5_exact : (q11EdgeS001G007082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G007082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G007082P03AtanP5 = N3.frac (129332430452170638505591850169920285442418883331324412035140771900089899318254119990489429990137229956201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_681a6e2c666f0d48
  have hBridge2 : q11EdgeS001G007082P03AtanP4 = N3.frac (194699999869741057447453964483885540138414832316669106481895782878894654838170905761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ab4b05cfd8fd0b22
  have hBridge3 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge10 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194699999869741057447453964483885540138414832316669106481895782878894654838170905761 : Int) * (664265179962491620041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (129332430452170638505591850169920285442418883331324412035140771900089899318254119990489429990137229956201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P03AtanP4 * (q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (129332430452170638505591850169920285442418883331324412035140771900089899318254119990489429990137229956201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129332430452170638505591850169920285442418883331324412035140771900089899318254119990489429990137229956201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (129332430452170638505591850169920285442418883331324412035140771900089899318254119990489429990137229956201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P03AtanP4 * (q11EdgeS001G007082P03AtanDown ^ 2)) = q11EdgeS001G007082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P03AtanDown ^ 2) 4 q11EdgeS001G007082P03AtanP4 q11EdgeS001G007082P03AtanP5 q11EdgeS001G007082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a89c1c360ecdde26 : q11EdgeS001G007082P03AtanP6 = N3.frac (85911030189297560635210942874283753932712590392365226306889143438245826454340827971336928903375450275113852537431055963824241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanP6_exact : (q11EdgeS001G007082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G007082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G007082P03AtanP6 = N3.frac (85911030189297560635210942874283753932712590392365226306889143438245826454340827971336928903375450275113852537431055963824241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a89c1c360ecdde26
  have hBridge2 : q11EdgeS001G007082P03AtanP5 = N3.frac (129332430452170638505591850169920285442418883331324412035140771900089899318254119990489429990137229956201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_681a6e2c666f0d48
  have hBridge3 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25773342429 : Int) * (25773342429 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (664265179962491620041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G007082P03AtanDown ^ 2) = (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanDown) := pow_two q11EdgeS001G007082P03AtanDown
  have hBridge10 : (q11EdgeS001G007082P03AtanDown ^ 2) = N3.frac (664265179962491620041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129332430452170638505591850169920285442418883331324412035140771900089899318254119990489429990137229956201 : Int) * (664265179962491620041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (85911030189297560635210942874283753932712590392365226306889143438245826454340827971336928903375450275113852537431055963824241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G007082P03AtanP5 * (q11EdgeS001G007082P03AtanDown ^ 2)) = N3.frac (85911030189297560635210942874283753932712590392365226306889143438245826454340827971336928903375450275113852537431055963824241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85911030189297560635210942874283753932712590392365226306889143438245826454340827971336928903375450275113852537431055963824241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (85911030189297560635210942874283753932712590392365226306889143438245826454340827971336928903375450275113852537431055963824241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G007082P03AtanP5 * (q11EdgeS001G007082P03AtanDown ^ 2)) = q11EdgeS001G007082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G007082P03AtanDown ^ 2) 5 q11EdgeS001G007082P03AtanP5 q11EdgeS001G007082P03AtanP6 q11EdgeS001G007082P03AtanP5_exact hBridge19
def q11EdgeS001G007082P03AtanSeries : QI := ⟨((98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859 : Rat) / (5005 * 2 ^ 507)), ((98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G007082P03AtanShifted : QI := ⟨((98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859 : Rat) / (5005 * 2 ^ 507)), ((98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G007082P03AtanPositive : QI := ⟨((60955437627193546808441613946576231544194911789763847697716399610562682920083618731625268408107936793335727413315629241605513025370620546603626822307654525423390488639719 : Rat) / (95462799072265625 * 2 ^ 507)), ((60955437627229925119311847589359056976097884325681371675977763100245064009056112369751778853440488166885230218845107394899313485063141629638501345029759823676038307006233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G007082P03AtanValue : QI := ⟨((837799927943 : Rat) / 549755813888), ((104724990993 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_f32f0cf6d7909d60 : q11EdgeS001G007082P03AtanSeries.lo = N3.frac (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2174e2bfc8408f6c : q11EdgeS001G007082P03AtanSeries.hi = N3.frac (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanSeries_exact : atser q11EdgeS001G007082P03AtanRatio = q11EdgeS001G007082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G007082P03AtanRatio q11EdgeS001G007082P03AtanDown q11EdgeS001G007082P03AtanUp q11EdgeS001G007082P03AtanH0 q11EdgeS001G007082P03AtanP6 q11EdgeS001G007082P03AtanSeries
    q11EdgeS001G007082P03AtanDown_exact q11EdgeS001G007082P03AtanUp_exact q11EdgeS001G007082P03AtanH0_exact q11EdgeS001G007082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P03AtanDown = N3.frac (25773342429) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G007082P03AtanUp = N3.frac (51546684859) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G007082P03AtanH0 = N3.frac (970155090804482488476263147073320656130755578693048452425137716919043303437884954986751634152304622201013294498255435173) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4c733b4425229a06
  have hBridge7 : q11EdgeS001G007082P03AtanP6 = N3.frac (85911030189297560635210942874283753932712590392365226306889143438245826454340827971336928903375450275113852537431055963824241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a89c1c360ecdde26
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25773342429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25773342429 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G007082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (25773342429 : Int) * (970155090804482488476263147073320656130755578693048452425137716919043303437884954986751634152304622201013294498255435173 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (25004139364541516263632776527833882440576921728157994046241589865637769930583961876380801025382678167506191309884959073824139855217 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanH0) = N3.frac (25004139364541516263632776527833882440576921728157994046241589865637769930583961876380801025382678167506191309884959073824139855217) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25773342429 : Int) * (85911030189297560635210942874283753932712590392365226306889143438245826454340827971336928903375450275113852537431055963824241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2214214399496922721225682385346872688219377017022044444839532935576408100287833092780648065559922933892571578408621145334704799664021389 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanP6) = N3.frac (2214214399496922721225682385346872688219377017022044444839532935576408100287833092780648065559922933892571578408621145334704799664021389) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2214214399496922721225682385346872688219377017022044444839532935576408100287833092780648065559922933892571578408621145334704799664021389 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2214214399496922721225682385346872688219377017022044444839532935576408100287833092780648065559922933892571578408621145334704799664021389 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanP6) / (13 : Rat)) = N3.frac (2214214399496922721225682385346872688219377017022044444839532935576408100287833092780648065559922933892571578408621145334704799664021389) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((25004139364541516263632776527833882440576921728157994046241589865637769930583961876380801025382678167506191309884959073824139855217 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2214214399496922721225682385346872688219377017022044444839532935576408100287833092780648065559922933892571578408621145334704799664021389 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanH0) - ((q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanP6) / (13 : Rat))) = N3.frac (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((25004139364541516263632776527833882440576921728157994046241589865637769930583961876380801025382678167506191309884959073824139855217 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2214214399496922721225682385346872688219377017022044444839532935576408100287833092780648065559922933892571578408621145334704799664021389 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (98241486443869489216208955700156404467769150645560635551837858005503173226158592352768333519887136738302780618342846579445752732052473801976453153904325389 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanH0) + ((q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanP6) / (13 : Rat))) = N3.frac (98241486443869489216208955700156404467769150645560635551837858005503173226158592352768333519887136738302780618342846579445752732052473801976453153904325389) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51546684859 : Int) * 549755813888 - (25773342429 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G007082P03AtanUp - q11EdgeS001G007082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((98241486443869489216208955700156404467769150645560635551837858005503173226158592352768333519887136738302780618342846579445752732052473801976453153904325389 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanH0) + ((q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P03AtanUp - q11EdgeS001G007082P03AtanDown)) = N3.frac (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G007082P03AtanSeries.lo = N3.frac (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f32f0cf6d7909d60
  have hBridge52 : q11EdgeS001G007082P03AtanSeries.hi = N3.frac (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2174e2bfc8408f6c
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanH0) - ((q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanP6) / (13 : Rat))) = q11EdgeS001G007082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanH0) + ((q11EdgeS001G007082P03AtanDown * q11EdgeS001G007082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G007082P03AtanUp - q11EdgeS001G007082P03AtanDown)) = q11EdgeS001G007082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4c0afe88666a45a5 : q11EdgeS001G007082P03AtanShifted.lo = N3.frac (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7a91fb874dae2db : q11EdgeS001G007082P03AtanShifted.hi = N3.frac (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanShifted_exact : atanS q11EdgeS001G007082P03AtanReduced = q11EdgeS001G007082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G007082P03AtanReduced q11EdgeS001G007082P03AtanRatio q11EdgeS001G007082P03AtanIndex q11EdgeS001G007082P03AtanSeries q11EdgeS001G007082P03AtanShifted
    q11EdgeS001G007082P03AtanIndex_exact q11EdgeS001G007082P03AtanRatio_exact q11EdgeS001G007082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P03AtanSeries.lo = N3.frac (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f32f0cf6d7909d60
  have hBridge5 : q11EdgeS001G007082P03AtanSeries.hi = N3.frac (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2174e2bfc8408f6c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G007082P03AtanSeries.lo) = N3.frac (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G007082P03AtanSeries.hi) = N3.frac (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G007082P03AtanShifted.lo = N3.frac (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c0afe88666a45a5
  have hBridge17 : q11EdgeS001G007082P03AtanShifted.hi = N3.frac (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7a91fb874dae2db
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G007082P03AtanSeries.lo) = q11EdgeS001G007082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G007082P03AtanSeries.hi) = q11EdgeS001G007082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G007082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bfefd3dfeb981d35 : q11EdgeS001G007082P03AtanPositive.lo = N3.frac (60955437627193546808441613946576231544194911789763847697716399610562682920083618731625268408107936793335727413315629241605513025370620546603626822307654525423390488639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b3de5f95a2cf692 : q11EdgeS001G007082P03AtanPositive.hi = N3.frac (60955437627229925119311847589359056976097884325681371675977763100245064009056112369751778853440488166885230218845107394899313485063141629638501345029759823676038307006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G007082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G007082P03AtanPositive_exact : atanP q11EdgeS001G007082P03AtanMagnitude = q11EdgeS001G007082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G007082P03AtanMagnitude q11EdgeS001G007082P03AtanReduced q11EdgeS001G007082P03AtanShifted q11EdgeS001G007082P03AtanPositive
    q11EdgeS001G007082P03AtanReduced_exact q11EdgeS001G007082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P03AtanMagnitude = N3.frac (2225462713375001361471) (104332889487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (104332889487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104332889487499999999 rfl
  have hInt7 : (1 : Int) * 104332889487500000000 < (2225462713375001361471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2121129823887501361470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G007082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G007082P03AtanShifted.lo = N3.frac (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4c0afe88666a45a5
  have hBridge24 : q11EdgeS001G007082P03AtanShifted.hi = N3.frac (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7a91fb874dae2db
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (98241486445776758685731848903045185490122031182703181170006581224503427203566427503255751357863471216553852068007755489389922671944040833015862073332790029 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60955437627193546808441613946576231544194911789763847697716399610562682920083618731625268408107936793335727413315629241605513025370620546603626822307654525423390488639719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P03AtanShifted.hi) = N3.frac (60955437627193546808441613946576231544194911789763847697716399610562682920083618731625268408107936793335727413315629241605513025370620546603626822307654525423390488639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (98241486443869487511263868087525909123993713928468665622917554898528950699718231958934096298255655297203770137202187482165637357414191894253757412607855859 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60955437627229925119311847589359056976097884325681371675977763100245064009056112369751778853440488166885230218845107394899313485063141629638501345029759823676038307006233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P03AtanShifted.lo) = N3.frac (60955437627229925119311847589359056976097884325681371675977763100245064009056112369751778853440488166885230218845107394899313485063141629638501345029759823676038307006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G007082P03AtanPositive.lo = N3.frac (60955437627193546808441613946576231544194911789763847697716399610562682920083618731625268408107936793335727413315629241605513025370620546603626822307654525423390488639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfefd3dfeb981d35
  have hBridge46 : q11EdgeS001G007082P03AtanPositive.hi = N3.frac (60955437627229925119311847589359056976097884325681371675977763100245064009056112369751778853440488166885230218845107394899313485063141629638501345029759823676038307006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b3de5f95a2cf692
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60955437627193546808441613946576231544194911789763847697716399610562682920083618731625268408107936793335727413315629241605513025370620546603626822307654525423390488639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60955437627193546808441613946576231544194911789763847697716399610562682920083618731625268408107936793335727413315629241605513025370620546603626822307654525423390488639719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G007082P03AtanShifted.hi) = q11EdgeS001G007082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60955437627229925119311847589359056976097884325681371675977763100245064009056112369751778853440488166885230218845107394899313485063141629638501345029759823676038307006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60955437627229925119311847589359056976097884325681371675977763100245064009056112369751778853440488166885230218845107394899313485063141629638501345029759823676038307006233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G007082P03AtanShifted.lo) = q11EdgeS001G007082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G007082P03AtanValue_exact : atanI q11EdgeS001G007082P03AtanArgument = q11EdgeS001G007082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G007082P03AtanArgument q11EdgeS001G007082P03AtanMagnitude q11EdgeS001G007082P03AtanPositive q11EdgeS001G007082P03AtanValue
    q11EdgeS001G007082P03AtanMagnitude_exact q11EdgeS001G007082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P03AtanArgument = N3.frac (2225462713375001361471) (104332889487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (104332889487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104332889487499999999 rfl
  have hInt7 : (0 : Int) * 104332889487500000000 ≤ (2225462713375001361471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225462713375001361471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G007082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G007082P03AtanPositive.lo = N3.frac (60955437627193546808441613946576231544194911789763847697716399610562682920083618731625268408107936793335727413315629241605513025370620546603626822307654525423390488639719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfefd3dfeb981d35
  have hBridge10 : q11EdgeS001G007082P03AtanPositive.hi = N3.frac (60955437627229925119311847589359056976097884325681371675977763100245064009056112369751778853440488166885230218845107394899313485063141629638501345029759823676038307006233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b3de5f95a2cf692
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1675599855886 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60955437627193546808441613946576231544194911789763847697716399610562682920083618731625268408107936793335727413315629241605513025370620546603626822307654525423390488639719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5819743017909602831461110749855391688475996262728788560878759345233912916305461724705176511152660959177396329311038408411658747933227402535874960144051749133473697234944 rfl
  have hInt13 : (60955437627193546808441613946576231544194911789763847697716399610562682920083618731625268408107936793335727413315629241605513025370620546603626822307654525423390488639719 : Int) * 1099511627776 < ((1675599855886 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34178596807579142430785018236038489553819642019608953800849446947054050098844431212772281526179248968899234173761320369423137074850357539436559806908748250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G007082P03AtanPositive.lo) = N3.frac (1675599855886) 1099511627776 := root129_rdn_cert (1675599855886 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1675599855888 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60955437627229925119311847589359056976097884325681371675977763100245064009056112369751778853440488166885230218845107394899313485063141629638501345029759823676038307006233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5819778993092805250797486852049084705879773002054055109041165416651913247439363553487940844379211654296063706135679036437795386022987114656535172534023023354471207927807 rfl
  have hInt17 : (60955437627229925119311847589359056976097884325681371675977763100245064009056112369751778853440488166885230218845107394899313485063141629638501345029759823676038307006233 : Int) * 1099511627776 ≤ (1675599855888 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34178560832395940011448642133844796536415865280283687252687040875636049767710529383989517192952698273780566796936679741397000436760597827315899594518776976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G007082P03AtanPositive.hi) = N3.frac (1675599855888) 1099511627776 := root129_rup_cert (1675599855888 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G007082P03AtanValue.lo = N3.frac (837799927943) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G007082P03AtanValue.hi = N3.frac (104724990993) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675599855886 : Int) * 549755813888 = (837799927943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G007082P03AtanPositive.lo) = q11EdgeS001G007082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675599855888 : Int) * 68719476736 = (104724990993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G007082P03AtanPositive.hi) = q11EdgeS001G007082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G007082P03 : EV := ⟨⟨((-688067994237 : Rat) / 1099511627776), ((-688067994231 : Rat) / 1099511627776)⟩, ⟨((1267937996245 : Rat) / 2199023255552), ((633968998125 : Rat) / 1099511627776)⟩, ⟨((837799927943 : Rat) / 549755813888), ((104724990993 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G007082P03AtU_exact : edge q11EdgeS001G007082P03U q11EdgeS001G007082Y = q11EdgeS001G007082P03 := by
  refine q11Edge082_exact q11EdgeS001G007082P03U q11EdgeS001G007082Y q11EdgeS001G007082P03LogArgument q11EdgeS001G007082P03AtanArgument q11EdgeS001G007082P03LogValue q11EdgeS001G007082P03AtanValue q11EdgeS001G007082P03
    q11EdgeS001G007082P03LogArgument_exact q11EdgeS001G007082P03AtanArgument_exact q11EdgeS001G007082P03LogValue_exact q11EdgeS001G007082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G007082P03U = N3.frac (2225462713375001361471) (1251660586461556551250) := rfl
  have hBridge5 : q11EdgeS001G007082Y = N3.frac (83466311590000000) (1001328469169245241) := rfl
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
  have hInt17 : 0 < (1251660586461556551250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251660586461556551249 rfl
  have hInt18 : (0 : Int) * 1251660586461556551250 ≤ (2225462713375001361471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225462713375001361471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G007082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001328469169245241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001328469169245240 rfl
  have hInt22 : (0 : Int) * 1001328469169245241 ≤ (83466311590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83466311590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G007082P03LogValue.lo = N3.frac (1267937996245) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G007082P03LogValue.hi = N3.frac (633968998125) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1267937996245 : Int) * (2199023255552 : Int) = (1267937996245 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.lo) = N3.frac (1267937996245) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (633968998125 : Int) * (1099511627776 : Int) = (633968998125 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.hi) = N3.frac (633968998125) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G007082P03AtanValue.lo = N3.frac (837799927943) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G007082P03AtanValue.hi = N3.frac (104724990993) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1267937996245 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-931085259307 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.lo) - (1 : Rat)) = N3.frac (-931085259307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251660586461556551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2752430737686817663423128535040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2225462713375001361471 : Int) * (-931085259307 : Int) * (2752430737686817663423128535040000 : Int) = (-2072095527560822959776704073960597 : Int) * 1251660586461556551250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2072095527560822959776704073960597) (2752430737686817663423128535040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (83466311590000000 : Int) * (837799927943 : Int) * (4300673027635652599098638336 : Int) = (546313045591953013745078125 : Int) * 1001328469169245241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G007082Y * q11EdgeS001G007082P03AtanValue.lo) = N3.frac (546313045591953013745078125) (4300673027635652599098638336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2752430737686817663423128535040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300673027635652599098638336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2752430737686817663423128535040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2072095527560822959776704073960597 : Int) * 4300673027635652599098638336 + (546313045591953013745078125 : Int) * 2752430737686817663423128535040000) * (2752430737686817663423128535040000 : Int) = (-1722455178381973030979854073960597 : Int) * 2752430737686817663423128535040000 * 4300673027635652599098638336 := rfl
  have hBridge57 : ((q11EdgeS001G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P03AtanValue.lo)) = N3.frac (-1722455178381973030979854073960597) (2752430737686817663423128535040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((633968998125 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465542629651 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.hi) - (1 : Rat)) = N3.frac (-465542629651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251660586461556551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376215368843408831711564267520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2225462713375001361471 : Int) * (-465542629651 : Int) * (1376215368843408831711564267520000 : Int) = (-1036047763774847823104914533576621 : Int) * 1251660586461556551250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1036047763774847823104914533576621) (1376215368843408831711564267520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001328469169245241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537584128454456574887329792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (83466311590000000 : Int) * (104724990993 : Int) * (537584128454456574887329792 : Int) = (68289130699075636788046875 : Int) * 1001328469169245241 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G007082Y * q11EdgeS001G007082P03AtanValue.hi) = N3.frac (68289130699075636788046875) (537584128454456574887329792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376215368843408831711564267520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537584128454456574887329792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376215368843408831711564267520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1036047763774847823104914533576621 : Int) * 537584128454456574887329792 + (68289130699075636788046875 : Int) * 1376215368843408831711564267520000) * (1376215368843408831711564267520000 : Int) = (-861227589185214192927514533576621 : Int) * 1376215368843408831711564267520000 * 537584128454456574887329792 := rfl
  have hBridge77 : ((q11EdgeS001G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P03AtanValue.hi)) = N3.frac (-861227589185214192927514533576621) (1376215368843408831711564267520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2752430737686817663423128535040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-688067994237 : Int) * 2752430737686817663423128535040000 ≤ (-1722455178381973030979854073960597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2471301559903181417051869809737728 rfl
  have hInt80 : (-1722455178381973030979854073960597 : Int) * 1099511627776 < ((-688067994237 : Int)+1) * 2752430737686817663423128535040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281129177783636246371258725302271 rfl
  have hBridge81 : (rdn ((q11EdgeS001G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P03AtanValue.lo))) = N3.frac (-688067994237) 1099511627776 := root129_rdn_cert (-688067994237 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376215368843408831711564267520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-688067994231 : Int)-1) * 1376215368843408831711564267520000 < (-861227589185214192927514533576621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701309712380849520920702016815103 rfl
  have hInt84 : (-861227589185214192927514533576621 : Int) * 1099511627776 ≤ (-688067994231 : Int) * 1376215368843408831711564267520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 674905656462559310790862250704896 rfl
  have hBridge85 : (rup ((q11EdgeS001G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P03AtanValue.hi))) = N3.frac (-688067994231) 1099511627776 := root129_rup_cert (-688067994231 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G007082P03.g.lo = N3.frac (-688067994237) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-688067994237 : Int) * 1099511627776 = (-688067994237 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P03AtanValue.lo))) = q11EdgeS001G007082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G007082P03.g.hi = N3.frac (-688067994231) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-688067994231 : Int) * 1099511627776 = (-688067994231 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G007082Y * q11EdgeS001G007082P03AtanValue.hi))) = q11EdgeS001G007082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G007082P03.l.lo = N3.frac (1267937996245) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1267937996245 : Int) * 2199023255552 = (1267937996245 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.lo) = q11EdgeS001G007082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G007082P03.l.hi = N3.frac (633968998125) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (633968998125 : Int) * 1099511627776 = (633968998125 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G007082P03LogValue.hi) = q11EdgeS001G007082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G007082P03.a.lo = N3.frac (837799927943) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (837799927943 : Int) * 549755813888 = (837799927943 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G007082P03AtanValue.lo = q11EdgeS001G007082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G007082P03.a.hi = N3.frac (104724990993) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (104724990993 : Int) * 68719476736 = (104724990993 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G007082P03AtanValue.hi = q11EdgeS001G007082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G007082P03_exact : edge (q11EdgeS001G007082X - pinnedEdge 3) q11EdgeS001G007082Y = q11EdgeS001G007082P03 := by
  rw [q11EdgeS001G007082P03U_exact]
  exact q11EdgeS001G007082P03AtU_exact

end Li2Lean.P0.Q11Data
end
