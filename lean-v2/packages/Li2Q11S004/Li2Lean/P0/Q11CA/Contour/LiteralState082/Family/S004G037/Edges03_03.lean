/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G037.Coordinates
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
def q11EdgeS004G037082P03U : Rat := ((1848622150587323748399 : Rat) / 1737781023494164411250)
def q11EdgeS004G037082P03LogArgument : Rat := ((6614869437274286367662942311133451855063201 : Rat) / 3019882885616425601468633882846059126562500)
def q11EdgeS004G037082P03AtanArgument : Rat := ((616207383529107916133 : Rat) / 596048616737500000000)
theorem q11EdgeS004G037082P03U_exact : q11EdgeS004G037082X - pinnedEdge 3 = q11EdgeS004G037082P03U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1737781023494164411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 32 - (20 : Int) * 6951124093976657645000) * (1737781023494164411250 : Int) = (1848622150587323748399 : Int) * 6951124093976657645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G037082X - pinnedEdge 3) = N3.frac (1848622150587323748399) (1737781023494164411250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082P03U = N3.frac (1848622150587323748399) (1737781023494164411250) := rfl
  have hInt9 : (1737781023494164411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1737781023494164411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1848622150587323748399 : Int) * 1737781023494164411250 = (1848622150587323748399 : Int) * 1737781023494164411250 := rfl
  have hBridge12 : (q11EdgeS004G037082X - pinnedEdge 3) = q11EdgeS004G037082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082P03LogArgument_exact : q11EdgeS004G037082P03U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082P03LogArgument := by
  have hBridge1 : q11EdgeS004G037082P03U = N3.frac (1848622150587323748399) (1737781023494164411250) := rfl
  have hInt2 : (1737781023494164411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1737781023494164411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3019882885616425601468633882846059126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1848622150587323748399 : Int) * (1848622150587323748399 : Int) * (3019882885616425601468633882846059126562500 : Int) = (3417403855642101881367786061133451855063201 : Int) * 1737781023494164411250 * 1737781023494164411250 := rfl
  have hBridge6 : (q11EdgeS004G037082P03U * q11EdgeS004G037082P03U) = N3.frac (3417403855642101881367786061133451855063201) (3019882885616425601468633882846059126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03U ^ 2) = (q11EdgeS004G037082P03U * q11EdgeS004G037082P03U) := pow_two q11EdgeS004G037082P03U
  have hBridge8 : (q11EdgeS004G037082P03U ^ 2) = N3.frac (3417403855642101881367786061133451855063201) (3019882885616425601468633882846059126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt10 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1430516680170000000 : Int) * (1430516680170000000 : Int) * (1932725046794512384939925685021477841 : Int) = (2046377972244598071228900000000000000 : Int) * 1390224818795331529 * 1390224818795331529 := rfl
  have hBridge14 : (q11EdgeS004G037082Y * q11EdgeS004G037082Y) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G037082Y ^ 2) = (q11EdgeS004G037082Y * q11EdgeS004G037082Y) := pow_two q11EdgeS004G037082Y
  have hBridge16 : (q11EdgeS004G037082Y ^ 2) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := hBridge15.trans hBridge14
  have hInt17 : (3019882885616425601468633882846059126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3019882885616425601468633882846059126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3417403855642101881367786061133451855063201 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 3019882885616425601468633882846059126562500) * (3019882885616425601468633882846059126562500 : Int) = (6614869437274286367662942311133451855063201 : Int) * 3019882885616425601468633882846059126562500 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082P03U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (6614869437274286367662942311133451855063201) (3019882885616425601468633882846059126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082P03LogArgument = N3.frac (6614869437274286367662942311133451855063201) (3019882885616425601468633882846059126562500) := rfl
  have hInt23 : (3019882885616425601468633882846059126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3019882885616425601468633882846059126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6614869437274286367662942311133451855063201 : Int) * 3019882885616425601468633882846059126562500 = (6614869437274286367662942311133451855063201 : Int) * 3019882885616425601468633882846059126562500 := rfl
  have hBridge26 : ((q11EdgeS004G037082P03U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082P03AtanArgument_exact : q11EdgeS004G037082P03U / q11EdgeS004G037082Y = q11EdgeS004G037082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G037082P03U = N3.frac (1848622150587323748399) (1737781023494164411250) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (1737781023494164411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596048616737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1848622150587323748399 : Int) * 1390224818795331529 * (596048616737500000000 : Int) = (616207383529107916133 : Int) * 1737781023494164411250 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082P03U / q11EdgeS004G037082Y) = N3.frac (616207383529107916133) (596048616737500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082P03AtanArgument = N3.frac (616207383529107916133) (596048616737500000000) := rfl
  have hInt10 : (596048616737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (596048616737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (616207383529107916133 : Int) * 596048616737500000000 = (616207383529107916133 : Int) * 596048616737500000000 := rfl
  have hBridge13 : (q11EdgeS004G037082P03U / q11EdgeS004G037082Y) = q11EdgeS004G037082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082P03LogK : Int := 1
def q11EdgeS004G037082P03LogDown : Rat := ((1204206609657 : Rat) / 1099511627776)
def q11EdgeS004G037082P03LogUp : Rat := ((602103304829 : Rat) / 549755813888)
def q11EdgeS004G037082P03LogY : Rat := ((104694981881 : Rat) / 2303718237433)
theorem q11EdgeS004G037082P03LogK_exact : logRed q11EdgeS004G037082P03LogArgument = q11EdgeS004G037082P03LogK := by
  have hBridge1 : q11EdgeS004G037082P03LogArgument = N3.frac (6614869437274286367662942311133451855063201) (3019882885616425601468633882846059126562500) := rfl
  have hInt2 : (3019882885616425601468633882846059126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1150848399345841575978337878912319383510699 : Int) * 6614869437274286367662942311133451855063201 + (2520863289112258269565006742886034935558739 : Int) * 3019882885616425601468633882846059126562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082P03LogArgument.num = (6614869437274286367662942311133451855063201 : Int) ∧ q11EdgeS004G037082P03LogArgument.den = (3019882885616425601468633882846059126562500 : Nat) := N3.canonical hInt2 (-1150848399345841575978337878912319383510699) (2520863289112258269565006742886034935558739) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6614869437274286367662942311133451855063201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6614869437274286367662942311133451855063201 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6614869437274286367662942311133451855063201 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 3019882885616425601468633882846059126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (3019882885616425601468633882846059126562500 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 3019882885616425601468633882846059126562500 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (3019882885616425601468633882846059126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6039765771232851202937267765692118253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6614869437274286367662942311133451855063201 : Int) * 1 * (6039765771232851202937267765692118253125000 : Int) = (6614869437274286367662942311133451855063201 : Int) * 3019882885616425601468633882846059126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082P03LogArgument / pow2z (1 : Int)) = N3.frac (6614869437274286367662942311133451855063201) (6039765771232851202937267765692118253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6039765771232851202937267765692118253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6039765771232851202937267765692118253124999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6614869437274286367662942311133451855063201 : Int) * 3 ≤ (4 : Int) * 6039765771232851202937267765692118253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4314454773108545708760244129368117447310397 rfl
  have hBridge42 : (q11EdgeS004G037082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6039765771232851202937267765692118253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6039765771232851202937267765692118253124999 rfl
  have hInt45 : (2 : Int) * 6039765771232851202937267765692118253125000 ≤ (6614869437274286367662942311133451855063201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7765076769357156697114291402016119058939603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G037082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 141 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G037082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6614869437274286367662942311133451855063201 : Int) - (Nat.log2 3019882885616425601468633882846059126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G037082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G037082P03LogDown_exact : rdn (q11EdgeS004G037082P03LogArgument / pow2z q11EdgeS004G037082P03LogK) = q11EdgeS004G037082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G037082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P03LogArgument = N3.frac (6614869437274286367662942311133451855063201) (3019882885616425601468633882846059126562500) := rfl
  have hInt10 : (3019882885616425601468633882846059126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6039765771232851202937267765692118253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6614869437274286367662942311133451855063201 : Int) * 1 * (6039765771232851202937267765692118253125000 : Int) = (6614869437274286367662942311133451855063201 : Int) * 3019882885616425601468633882846059126562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P03LogArgument / pow2z q11EdgeS004G037082P03LogK) = N3.frac (6614869437274286367662942311133451855063201) (6039765771232851202937267765692118253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6039765771232851202937267765692118253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1204206609657 : Int) * 6039765771232851202937267765692118253125000 ≤ (6614869437274286367662942311133451855063201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4456124507206813249027915043885363438945976 rfl
  have hInt18 : (6614869437274286367662942311133451855063201 : Int) * 1099511627776 < ((1204206609657 : Int)+1) * 6039765771232851202937267765692118253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1583641264026037953909352721806754814179023 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082P03LogArgument / pow2z q11EdgeS004G037082P03LogK)) = N3.frac (1204206609657) 1099511627776 := root129_rdn_cert (1204206609657 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P03LogDown = N3.frac (1204206609657) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1204206609657 : Int) * 1099511627776 = (1204206609657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082P03LogArgument / pow2z q11EdgeS004G037082P03LogK)) = q11EdgeS004G037082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P03LogUp_exact : rup (q11EdgeS004G037082P03LogArgument / pow2z q11EdgeS004G037082P03LogK) = q11EdgeS004G037082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G037082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P03LogArgument = N3.frac (6614869437274286367662942311133451855063201) (3019882885616425601468633882846059126562500) := rfl
  have hInt10 : (3019882885616425601468633882846059126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6039765771232851202937267765692118253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6614869437274286367662942311133451855063201 : Int) * 1 * (6039765771232851202937267765692118253125000 : Int) = (6614869437274286367662942311133451855063201 : Int) * 3019882885616425601468633882846059126562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P03LogArgument / pow2z q11EdgeS004G037082P03LogK) = N3.frac (6614869437274286367662942311133451855063201) (6039765771232851202937267765692118253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6039765771232851202937267765692118253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1204206609658 : Int)-1) * 6039765771232851202937267765692118253125000 < (6614869437274286367662942311133451855063201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4456124507206813249027915043885363438945975 rfl
  have hInt18 : (6614869437274286367662942311133451855063201 : Int) * 1099511627776 ≤ (1204206609658 : Int) * 6039765771232851202937267765692118253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1583641264026037953909352721806754814179024 rfl
  have hBridge19 : (rup (q11EdgeS004G037082P03LogArgument / pow2z q11EdgeS004G037082P03LogK)) = N3.frac (1204206609658) 1099511627776 := root129_rup_cert (1204206609658 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P03LogUp = N3.frac (602103304829) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1204206609658 : Int) * 549755813888 = (602103304829 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082P03LogArgument / pow2z q11EdgeS004G037082P03LogK)) = q11EdgeS004G037082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P03LogY_exact : logCoordinate q11EdgeS004G037082P03LogDown = q11EdgeS004G037082P03LogY := by
  have hBridge1 : q11EdgeS004G037082P03LogDown = N3.frac (1204206609657) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1204206609657 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (104694981881 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082P03LogDown - (1 : Rat)) = N3.frac (104694981881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1204206609657 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2303718237433 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082P03LogDown + (1 : Rat)) = N3.frac (2303718237433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104694981881 : Int) * 1099511627776 * (2303718237433 : Int) = (104694981881 : Int) * 1099511627776 * (2303718237433 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082P03LogDown - (1 : Rat)) / (q11EdgeS004G037082P03LogDown + (1 : Rat))) = N3.frac (104694981881) (2303718237433) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082P03LogDown = ((q11EdgeS004G037082P03LogDown - (1 : Rat)) / (q11EdgeS004G037082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082P03LogDown = N3.frac (104694981881) (2303718237433) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt23 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104694981881 : Int) * 2303718237433 = (104694981881 : Int) * 2303718237433 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082P03LogDown = q11EdgeS004G037082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082P03LogH0 : Rat := ((2085441735278924972240320531253882334717421538616461414805717256396139030591206708942233366060300905358496824537394568313342196 : Rat) / 2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255)
def q11EdgeS004G037082P03LogH1 : Rat := ((131056169392724733614526683641137474846179230871520718566542917794948801593685437771409662791026814981 : Rat) / 392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295)
def q11EdgeS004G037082P03LogH2 : Rat := ((14820150242024648799659526000315246229994752635428075792689596889345552740256 : Rat) / 73991419888814742682741900336123657438358150734038642464633006685240235298655)
def q11EdgeS004G037082P03LogH3 : Rat := ((2792871124813205739492171844282402267003388177141135 : Rat) / 19518690437773114663919610797992705542203487483176853)
def q11EdgeS004G037082P03LogH4 : Rat := ((58476944245375056051407828 : Rat) / 525404654030659408080519411)
def q11EdgeS004G037082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P03LogP1 : Rat := ((10961039231062918298161 : Rat) / 5307117717481408162429489)
def q11EdgeS004G037082P03LogP2 : Rat := ((120144381024900371229984911020625476495981921 : Rat) / 28165498467205071665107663489166963264362896801121)
def q11EdgeS004G037082P03LogP3 : Rat := ((1316907273805704236906021805557487874965653018498629639023943547281 : Rat) / 149477615936999480167155354214391227148198284311189176696228296333818657169)
def q11EdgeS004G037082P03LogP4 : Rat := ((14434672291856440376813520035217312483403779102240279437332780198274364662036857958850241 : Rat) / 793295303906131241427472121175997979545894919833438532401652269068087966507290336126151854626856641)
def q11EdgeS004G037082P03LogP5 : Rat := ((158219009278575329805380764605057935985646609240573569238716144560287330741280159628420952281431216331984706801 : Rat) / 4210111562555027250824335333062427763315244583368997388578627170492301272823194064718361887684701887111499682273137873886449)
def q11EdgeS004G037082P03LogP6 : Rat := ((1734244767802372068586069583838810114416114327413078174143839530206394197055732677364475126773481179488194933790782216574397482492961 : Rat) / 22343557666209120981220393198414158606213551323242901548550991585542275715154829225123705376377981934615741218003734323586811306997003922114355094561)
theorem q11EdgeS004G037082P03LogH6_exact : hsum (q11EdgeS004G037082P03LogY ^ 2) 6 0 = q11EdgeS004G037082P03LogH6 := by
  have hBridge1 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt2 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge6 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge8 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082P03LogH5_exact : hsum (q11EdgeS004G037082P03LogY ^ 2) 5 1 = q11EdgeS004G037082P03LogH5 := by
  have hBridge1 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt2 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge6 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge8 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10961039231062918298161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5307117717481408162429489 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH6)) = q11EdgeS004G037082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P03LogY ^ 2) 5 0 q11EdgeS004G037082P03LogH6 q11EdgeS004G037082P03LogH5 q11EdgeS004G037082P03LogH6_exact hBridge32
theorem q11EdgeS004G037082P03LogH4_exact : hsum (q11EdgeS004G037082P03LogY ^ 2) 4 2 = q11EdgeS004G037082P03LogH4 := by
  have hBridge1 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt2 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge6 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge8 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P03LogH4 = N3.frac (58476944245375056051407828) (525404654030659408080519411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58378294892295489786724379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10961039231062918298161 : Int) * (1 : Int) * (58378294892295489786724379 : Int) = (10961039231062918298161 : Int) * 5307117717481408162429489 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH5) = N3.frac (10961039231062918298161) (58378294892295489786724379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58378294892295489786724379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (525404654030659408080519411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58378294892295489786724379 + (10961039231062918298161 : Int) * 9) * (525404654030659408080519411 : Int) = (58476944245375056051407828 : Int) * 9 * 58378294892295489786724379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH5)) = N3.frac (58476944245375056051407828) (525404654030659408080519411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (525404654030659408080519411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (525404654030659408080519411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58476944245375056051407828 : Int) * 525404654030659408080519411 = (58476944245375056051407828 : Int) * 525404654030659408080519411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH5)) = q11EdgeS004G037082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P03LogY ^ 2) 4 1 q11EdgeS004G037082P03LogH5 q11EdgeS004G037082P03LogH4 q11EdgeS004G037082P03LogH5_exact hBridge32
theorem q11EdgeS004G037082P03LogH3_exact : hsum (q11EdgeS004G037082P03LogY ^ 2) 3 3 = q11EdgeS004G037082P03LogH3 := by
  have hBridge1 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt2 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge6 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge8 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P03LogH3 = N3.frac (2792871124813205739492171844282402267003388177141135) (19518690437773114663919610797992705542203487483176853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P03LogH4 = N3.frac (58476944245375056051407828) (525404654030659408080519411) := rfl
  have hInt19 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (525404654030659408080519411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2788384348253302094845658685427529363171926783310979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10961039231062918298161 : Int) * (58476944245375056051407828 : Int) * (2788384348253302094845658685427529363171926783310979 : Int) = (640968079986234949501879836410414833065913404308 : Int) * 5307117717481408162429489 * 525404654030659408080519411 := rfl
  have hBridge23 : ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH4) = N3.frac (640968079986234949501879836410414833065913404308) (2788384348253302094845658685427529363171926783310979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2788384348253302094845658685427529363171926783310979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19518690437773114663919610797992705542203487483176853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2788384348253302094845658685427529363171926783310979 + (640968079986234949501879836410414833065913404308 : Int) * 7) * (19518690437773114663919610797992705542203487483176853 : Int) = (2792871124813205739492171844282402267003388177141135 : Int) * 7 * 2788384348253302094845658685427529363171926783310979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH4)) = N3.frac (2792871124813205739492171844282402267003388177141135) (19518690437773114663919610797992705542203487483176853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19518690437773114663919610797992705542203487483176853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19518690437773114663919610797992705542203487483176853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2792871124813205739492171844282402267003388177141135 : Int) * 19518690437773114663919610797992705542203487483176853 = (2792871124813205739492171844282402267003388177141135 : Int) * 19518690437773114663919610797992705542203487483176853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH4)) = q11EdgeS004G037082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P03LogY ^ 2) 3 2 q11EdgeS004G037082P03LogH4 q11EdgeS004G037082P03LogH3 q11EdgeS004G037082P03LogH4_exact hBridge32
theorem q11EdgeS004G037082P03LogH2_exact : hsum (q11EdgeS004G037082P03LogY ^ 2) 2 4 = q11EdgeS004G037082P03LogH2 := by
  have hBridge1 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt2 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge6 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge8 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P03LogH2 = N3.frac (14820150242024648799659526000315246229994752635428075792689596889345552740256) (73991419888814742682741900336123657438358150734038642464633006685240235298655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P03LogH3 = N3.frac (2792871124813205739492171844282402267003388177141135) (19518690437773114663919610797992705542203487483176853) := rfl
  have hInt19 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19518690437773114663919610797992705542203487483176853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14798283977762948536548380067224731487671630146807728492926601337048047059731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10961039231062918298161 : Int) * (2792871124813205739492171844282402267003388177141135 : Int) * (14798283977762948536548380067224731487671630146807728492926601337048047059731 : Int) = (4373252852340052622229186618102948464624497724069459952599110459501136105 : Int) * 5307117717481408162429489 * 19518690437773114663919610797992705542203487483176853 := rfl
  have hBridge23 : ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH3) = N3.frac (4373252852340052622229186618102948464624497724069459952599110459501136105) (14798283977762948536548380067224731487671630146807728492926601337048047059731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14798283977762948536548380067224731487671630146807728492926601337048047059731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73991419888814742682741900336123657438358150734038642464633006685240235298655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14798283977762948536548380067224731487671630146807728492926601337048047059731 + (4373252852340052622229186618102948464624497724069459952599110459501136105 : Int) * 5) * (73991419888814742682741900336123657438358150734038642464633006685240235298655 : Int) = (14820150242024648799659526000315246229994752635428075792689596889345552740256 : Int) * 5 * 14798283977762948536548380067224731487671630146807728492926601337048047059731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH3)) = N3.frac (14820150242024648799659526000315246229994752635428075792689596889345552740256) (73991419888814742682741900336123657438358150734038642464633006685240235298655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73991419888814742682741900336123657438358150734038642464633006685240235298655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73991419888814742682741900336123657438358150734038642464633006685240235298655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14820150242024648799659526000315246229994752635428075792689596889345552740256 : Int) * 73991419888814742682741900336123657438358150734038642464633006685240235298655 = (14820150242024648799659526000315246229994752635428075792689596889345552740256 : Int) * 73991419888814742682741900336123657438358150734038642464633006685240235298655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH3)) = q11EdgeS004G037082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P03LogY ^ 2) 2 3 q11EdgeS004G037082P03LogH3 q11EdgeS004G037082P03LogH2 q11EdgeS004G037082P03LogH3_exact hBridge32
theorem q11EdgeS004G037082P03LogH1_exact : hsum (q11EdgeS004G037082P03LogY ^ 2) 1 5 = q11EdgeS004G037082P03LogH1 := by
  have hBridge1 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt2 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge6 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge8 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P03LogH1 = N3.frac (131056169392724733614526683641137474846179230871520718566542917794948801593685437771409662791026814981) (392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P03LogH2 = N3.frac (14820150242024648799659526000315246229994752635428075792689596889345552740256) (73991419888814742682741900336123657438358150734038642464633006685240235298655) := rfl
  have hInt19 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73991419888814742682741900336123657438358150734038642464633006685240235298655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10961039231062918298161 : Int) * (14820150242024648799659526000315246229994752635428075792689596889345552740256 : Int) * (392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 : Int) = (162444248213078778993783647097808221106569099003360720270293398714287119982532310594606777595469216 : Int) * 5307117717481408162429489 * 73991419888814742682741900336123657438358150734038642464633006685240235298655 := rfl
  have hBridge23 : ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH2) = N3.frac (162444248213078778993783647097808221106569099003360720270293398714287119982532310594606777595469216) (392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 + (162444248213078778993783647097808221106569099003360720270293398714287119982532310594606777595469216 : Int) * 3) * (392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 : Int) = (131056169392724733614526683641137474846179230871520718566542917794948801593685437771409662791026814981 : Int) * 3 * 392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH2)) = N3.frac (131056169392724733614526683641137474846179230871520718566542917794948801593685437771409662791026814981) (392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131056169392724733614526683641137474846179230871520718566542917794948801593685437771409662791026814981 : Int) * 392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 = (131056169392724733614526683641137474846179230871520718566542917794948801593685437771409662791026814981 : Int) * 392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH2)) = q11EdgeS004G037082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P03LogY ^ 2) 1 4 q11EdgeS004G037082P03LogH2 q11EdgeS004G037082P03LogH1 q11EdgeS004G037082P03LogH2_exact hBridge32
theorem q11EdgeS004G037082P03LogH0_exact : hsum (q11EdgeS004G037082P03LogY ^ 2) 0 6 = q11EdgeS004G037082P03LogH0 := by
  have hBridge1 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt2 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge6 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge8 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P03LogH0 = N3.frac (2085441735278924972240320531253882334717421538616461414805717256396139030591206708942233366060300905358496824537394568313342196) (2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P03LogH1 = N3.frac (131056169392724733614526683641137474846179230871520718566542917794948801593685437771409662791026814981) (392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295) := rfl
  have hInt19 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10961039231062918298161 : Int) * (131056169392724733614526683641137474846179230871520718566542917794948801593685437771409662791026814981 : Int) * (2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 : Int) = (1436511814186483082274541387980591876375469848807707459296807002449900543725646906644231656373471238304481812191320739549941 : Int) * 5307117717481408162429489 * 392681175433534964506598699982118999875217985317552073538817873188703543421108716382445168040294037295 := rfl
  have hBridge23 : ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH1) = N3.frac (1436511814186483082274541387980591876375469848807707459296807002449900543725646906644231656373471238304481812191320739549941) (2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 + (1436511814186483082274541387980591876375469848807707459296807002449900543725646906644231656373471238304481812191320739549941 : Int) * 1) * (2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 : Int) = (2085441735278924972240320531253882334717421538616461414805717256396139030591206708942233366060300905358496824537394568313342196 : Int) * 1 * 2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH1)) = N3.frac (2085441735278924972240320531253882334717421538616461414805717256396139030591206708942233366060300905358496824537394568313342196) (2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2085441735278924972240320531253882334717421538616461414805717256396139030591206708942233366060300905358496824537394568313342196 : Int) * 2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 = (2085441735278924972240320531253882334717421538616461414805717256396139030591206708942233366060300905358496824537394568313342196 : Int) * 2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P03LogY ^ 2) * q11EdgeS004G037082P03LogH1)) = q11EdgeS004G037082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P03LogY ^ 2) 0 5 q11EdgeS004G037082P03LogH1 q11EdgeS004G037082P03LogH0 q11EdgeS004G037082P03LogH1_exact hBridge32
theorem q11EdgeS004G037082P03LogP0_exact : (q11EdgeS004G037082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P03LogP0 := by
  have hBridge1 : q11EdgeS004G037082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082P03LogP1_exact : (q11EdgeS004G037082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P03LogP1 := by
  have hBridge1 : q11EdgeS004G037082P03LogP1 = N3.frac (10961039231062918298161) (5307117717481408162429489) := rfl
  have hBridge2 : q11EdgeS004G037082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt4 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge8 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge10 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10961039231062918298161 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 1 * 5307117717481408162429489 := rfl
  have hBridge15 : (q11EdgeS004G037082P03LogP0 * (q11EdgeS004G037082P03LogY ^ 2)) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10961039231062918298161 : Int) * 5307117717481408162429489 = (10961039231062918298161 : Int) * 5307117717481408162429489 := rfl
  have hBridge19 : (q11EdgeS004G037082P03LogP0 * (q11EdgeS004G037082P03LogY ^ 2)) = q11EdgeS004G037082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P03LogY ^ 2) 0 q11EdgeS004G037082P03LogP0 q11EdgeS004G037082P03LogP1 q11EdgeS004G037082P03LogP0_exact hBridge19
theorem q11EdgeS004G037082P03LogP2_exact : (q11EdgeS004G037082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P03LogP2 := by
  have hBridge1 : q11EdgeS004G037082P03LogP2 = N3.frac (120144381024900371229984911020625476495981921) (28165498467205071665107663489166963264362896801121) := rfl
  have hBridge2 : q11EdgeS004G037082P03LogP1 = N3.frac (10961039231062918298161) (5307117717481408162429489) := rfl
  have hBridge3 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt4 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge8 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge10 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge9.trans hBridge8
  have hInt11 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28165498467205071665107663489166963264362896801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10961039231062918298161 : Int) * (10961039231062918298161 : Int) * (28165498467205071665107663489166963264362896801121 : Int) = (120144381024900371229984911020625476495981921 : Int) * 5307117717481408162429489 * 5307117717481408162429489 := rfl
  have hBridge15 : (q11EdgeS004G037082P03LogP1 * (q11EdgeS004G037082P03LogY ^ 2)) = N3.frac (120144381024900371229984911020625476495981921) (28165498467205071665107663489166963264362896801121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28165498467205071665107663489166963264362896801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28165498467205071665107663489166963264362896801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120144381024900371229984911020625476495981921 : Int) * 28165498467205071665107663489166963264362896801121 = (120144381024900371229984911020625476495981921 : Int) * 28165498467205071665107663489166963264362896801121 := rfl
  have hBridge19 : (q11EdgeS004G037082P03LogP1 * (q11EdgeS004G037082P03LogY ^ 2)) = q11EdgeS004G037082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P03LogY ^ 2) 1 q11EdgeS004G037082P03LogP1 q11EdgeS004G037082P03LogP2 q11EdgeS004G037082P03LogP1_exact hBridge19
theorem q11EdgeS004G037082P03LogP3_exact : (q11EdgeS004G037082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P03LogP3 := by
  have hBridge1 : q11EdgeS004G037082P03LogP3 = N3.frac (1316907273805704236906021805557487874965653018498629639023943547281) (149477615936999480167155354214391227148198284311189176696228296333818657169) := rfl
  have hBridge2 : q11EdgeS004G037082P03LogP2 = N3.frac (120144381024900371229984911020625476495981921) (28165498467205071665107663489166963264362896801121) := rfl
  have hBridge3 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt4 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge8 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge10 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge9.trans hBridge8
  have hInt11 : (28165498467205071665107663489166963264362896801121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (149477615936999480167155354214391227148198284311189176696228296333818657169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120144381024900371229984911020625476495981921 : Int) * (10961039231062918298161 : Int) * (149477615936999480167155354214391227148198284311189176696228296333818657169 : Int) = (1316907273805704236906021805557487874965653018498629639023943547281 : Int) * 28165498467205071665107663489166963264362896801121 * 5307117717481408162429489 := rfl
  have hBridge15 : (q11EdgeS004G037082P03LogP2 * (q11EdgeS004G037082P03LogY ^ 2)) = N3.frac (1316907273805704236906021805557487874965653018498629639023943547281) (149477615936999480167155354214391227148198284311189176696228296333818657169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (149477615936999480167155354214391227148198284311189176696228296333818657169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (149477615936999480167155354214391227148198284311189176696228296333818657169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1316907273805704236906021805557487874965653018498629639023943547281 : Int) * 149477615936999480167155354214391227148198284311189176696228296333818657169 = (1316907273805704236906021805557487874965653018498629639023943547281 : Int) * 149477615936999480167155354214391227148198284311189176696228296333818657169 := rfl
  have hBridge19 : (q11EdgeS004G037082P03LogP2 * (q11EdgeS004G037082P03LogY ^ 2)) = q11EdgeS004G037082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P03LogY ^ 2) 2 q11EdgeS004G037082P03LogP2 q11EdgeS004G037082P03LogP3 q11EdgeS004G037082P03LogP2_exact hBridge19
theorem q11EdgeS004G037082P03LogP4_exact : (q11EdgeS004G037082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P03LogP4 := by
  have hBridge1 : q11EdgeS004G037082P03LogP4 = N3.frac (14434672291856440376813520035217312483403779102240279437332780198274364662036857958850241) (793295303906131241427472121175997979545894919833438532401652269068087966507290336126151854626856641) := rfl
  have hBridge2 : q11EdgeS004G037082P03LogP3 = N3.frac (1316907273805704236906021805557487874965653018498629639023943547281) (149477615936999480167155354214391227148198284311189176696228296333818657169) := rfl
  have hBridge3 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt4 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge8 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge10 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge9.trans hBridge8
  have hInt11 : (149477615936999480167155354214391227148198284311189176696228296333818657169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (793295303906131241427472121175997979545894919833438532401652269068087966507290336126151854626856641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1316907273805704236906021805557487874965653018498629639023943547281 : Int) * (10961039231062918298161 : Int) * (793295303906131241427472121175997979545894919833438532401652269068087966507290336126151854626856641 : Int) = (14434672291856440376813520035217312483403779102240279437332780198274364662036857958850241 : Int) * 149477615936999480167155354214391227148198284311189176696228296333818657169 * 5307117717481408162429489 := rfl
  have hBridge15 : (q11EdgeS004G037082P03LogP3 * (q11EdgeS004G037082P03LogY ^ 2)) = N3.frac (14434672291856440376813520035217312483403779102240279437332780198274364662036857958850241) (793295303906131241427472121175997979545894919833438532401652269068087966507290336126151854626856641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (793295303906131241427472121175997979545894919833438532401652269068087966507290336126151854626856641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (793295303906131241427472121175997979545894919833438532401652269068087966507290336126151854626856641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14434672291856440376813520035217312483403779102240279437332780198274364662036857958850241 : Int) * 793295303906131241427472121175997979545894919833438532401652269068087966507290336126151854626856641 = (14434672291856440376813520035217312483403779102240279437332780198274364662036857958850241 : Int) * 793295303906131241427472121175997979545894919833438532401652269068087966507290336126151854626856641 := rfl
  have hBridge19 : (q11EdgeS004G037082P03LogP3 * (q11EdgeS004G037082P03LogY ^ 2)) = q11EdgeS004G037082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P03LogY ^ 2) 3 q11EdgeS004G037082P03LogP3 q11EdgeS004G037082P03LogP4 q11EdgeS004G037082P03LogP3_exact hBridge19
theorem q11EdgeS004G037082P03LogP5_exact : (q11EdgeS004G037082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P03LogP5 := by
  have hBridge1 : q11EdgeS004G037082P03LogP5 = N3.frac (158219009278575329805380764605057935985646609240573569238716144560287330741280159628420952281431216331984706801) (4210111562555027250824335333062427763315244583368997388578627170492301272823194064718361887684701887111499682273137873886449) := rfl
  have hBridge2 : q11EdgeS004G037082P03LogP4 = N3.frac (14434672291856440376813520035217312483403779102240279437332780198274364662036857958850241) (793295303906131241427472121175997979545894919833438532401652269068087966507290336126151854626856641) := rfl
  have hBridge3 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt4 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge8 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge10 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge9.trans hBridge8
  have hInt11 : (793295303906131241427472121175997979545894919833438532401652269068087966507290336126151854626856641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4210111562555027250824335333062427763315244583368997388578627170492301272823194064718361887684701887111499682273137873886449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14434672291856440376813520035217312483403779102240279437332780198274364662036857958850241 : Int) * (10961039231062918298161 : Int) * (4210111562555027250824335333062427763315244583368997388578627170492301272823194064718361887684701887111499682273137873886449 : Int) = (158219009278575329805380764605057935985646609240573569238716144560287330741280159628420952281431216331984706801 : Int) * 793295303906131241427472121175997979545894919833438532401652269068087966507290336126151854626856641 * 5307117717481408162429489 := rfl
  have hBridge15 : (q11EdgeS004G037082P03LogP4 * (q11EdgeS004G037082P03LogY ^ 2)) = N3.frac (158219009278575329805380764605057935985646609240573569238716144560287330741280159628420952281431216331984706801) (4210111562555027250824335333062427763315244583368997388578627170492301272823194064718361887684701887111499682273137873886449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4210111562555027250824335333062427763315244583368997388578627170492301272823194064718361887684701887111499682273137873886449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4210111562555027250824335333062427763315244583368997388578627170492301272823194064718361887684701887111499682273137873886449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158219009278575329805380764605057935985646609240573569238716144560287330741280159628420952281431216331984706801 : Int) * 4210111562555027250824335333062427763315244583368997388578627170492301272823194064718361887684701887111499682273137873886449 = (158219009278575329805380764605057935985646609240573569238716144560287330741280159628420952281431216331984706801 : Int) * 4210111562555027250824335333062427763315244583368997388578627170492301272823194064718361887684701887111499682273137873886449 := rfl
  have hBridge19 : (q11EdgeS004G037082P03LogP4 * (q11EdgeS004G037082P03LogY ^ 2)) = q11EdgeS004G037082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P03LogY ^ 2) 4 q11EdgeS004G037082P03LogP4 q11EdgeS004G037082P03LogP5 q11EdgeS004G037082P03LogP4_exact hBridge19
theorem q11EdgeS004G037082P03LogP6_exact : (q11EdgeS004G037082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P03LogP6 := by
  have hBridge1 : q11EdgeS004G037082P03LogP6 = N3.frac (1734244767802372068586069583838810114416114327413078174143839530206394197055732677364475126773481179488194933790782216574397482492961) (22343557666209120981220393198414158606213551323242901548550991585542275715154829225123705376377981934615741218003734323586811306997003922114355094561) := rfl
  have hBridge2 : q11EdgeS004G037082P03LogP5 = N3.frac (158219009278575329805380764605057935985646609240573569238716144560287330741280159628420952281431216331984706801) (4210111562555027250824335333062427763315244583368997388578627170492301272823194064718361887684701887111499682273137873886449) := rfl
  have hBridge3 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hInt4 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge8 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge10 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge9.trans hBridge8
  have hInt11 : (4210111562555027250824335333062427763315244583368997388578627170492301272823194064718361887684701887111499682273137873886449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22343557666209120981220393198414158606213551323242901548550991585542275715154829225123705376377981934615741218003734323586811306997003922114355094561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158219009278575329805380764605057935985646609240573569238716144560287330741280159628420952281431216331984706801 : Int) * (10961039231062918298161 : Int) * (22343557666209120981220393198414158606213551323242901548550991585542275715154829225123705376377981934615741218003734323586811306997003922114355094561 : Int) = (1734244767802372068586069583838810114416114327413078174143839530206394197055732677364475126773481179488194933790782216574397482492961 : Int) * 4210111562555027250824335333062427763315244583368997388578627170492301272823194064718361887684701887111499682273137873886449 * 5307117717481408162429489 := rfl
  have hBridge15 : (q11EdgeS004G037082P03LogP5 * (q11EdgeS004G037082P03LogY ^ 2)) = N3.frac (1734244767802372068586069583838810114416114327413078174143839530206394197055732677364475126773481179488194933790782216574397482492961) (22343557666209120981220393198414158606213551323242901548550991585542275715154829225123705376377981934615741218003734323586811306997003922114355094561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22343557666209120981220393198414158606213551323242901548550991585542275715154829225123705376377981934615741218003734323586811306997003922114355094561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22343557666209120981220393198414158606213551323242901548550991585542275715154829225123705376377981934615741218003734323586811306997003922114355094561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1734244767802372068586069583838810114416114327413078174143839530206394197055732677364475126773481179488194933790782216574397482492961 : Int) * 22343557666209120981220393198414158606213551323242901548550991585542275715154829225123705376377981934615741218003734323586811306997003922114355094561 = (1734244767802372068586069583838810114416114327413078174143839530206394197055732677364475126773481179488194933790782216574397482492961 : Int) * 22343557666209120981220393198414158606213551323242901548550991585542275715154829225123705376377981934615741218003734323586811306997003922114355094561 := rfl
  have hBridge19 : (q11EdgeS004G037082P03LogP5 * (q11EdgeS004G037082P03LogY ^ 2)) = q11EdgeS004G037082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P03LogY ^ 2) 5 q11EdgeS004G037082P03LogP5 q11EdgeS004G037082P03LogP6 q11EdgeS004G037082P03LogP5_exact hBridge19
def q11EdgeS004G037082P03LogPositive : QI := ⟨((431064638107 : Rat) / 549755813888), ((107766159527 : Rat) / 137438953472)⟩
theorem q11EdgeS004G037082P03LogPositive_exact : logPos q11EdgeS004G037082P03LogArgument q11EdgeS004G037082P03LogK = q11EdgeS004G037082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082P03LogArgument q11EdgeS004G037082P03LogK q11EdgeS004G037082P03LogDown q11EdgeS004G037082P03LogUp q11EdgeS004G037082P03LogY q11EdgeS004G037082P03LogH0 q11EdgeS004G037082P03LogP6 q11EdgeS004G037082P03LogPositive
    q11EdgeS004G037082P03LogDown_exact q11EdgeS004G037082P03LogUp_exact q11EdgeS004G037082P03LogY_exact q11EdgeS004G037082P03LogH0_exact q11EdgeS004G037082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P03LogDown = N3.frac (1204206609657) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082P03LogUp = N3.frac (602103304829) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082P03LogY = N3.frac (104694981881) (2303718237433) := rfl
  have hBridge7 : q11EdgeS004G037082P03LogH0 = N3.frac (2085441735278924972240320531253882334717421538616461414805717256396139030591206708942233366060300905358496824537394568313342196) (2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255) := rfl
  have hBridge8 : q11EdgeS004G037082P03LogP6 = N3.frac (1734244767802372068586069583838810114416114327413078174143839530206394197055732677364475126773481179488194933790782216574397482492961) (22343557666209120981220393198414158606213551323242901548550991585542275715154829225123705376377981934615741218003734323586811306997003922114355094561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1204206609657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1204206609656 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2303718237433 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2303718237432 rfl
  have hInt15 : (0 : Int) * 2303718237433 ≤ (104694981881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104694981881 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G037082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104694981881 : Int) * (2085441735278924972240320531253882334717421538616461414805717256396139030591206708942233366060300905358496824537394568313342196 : Int) * (4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415 : Int) = (218335284688908248449858785997257505244146425240489569631420193293602807166103291110632762935356843639915720854338560536513177940772750676 : Int) * 2303718237433 * 2084005223464738489158045989865901742841046068767653707346420449393689130047481062035589134403927434120192342725203247573792255 := rfl
  have hBridge21 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogH0) = N3.frac (218335284688908248449858785997257505244146425240489569631420193293602807166103291110632762935356843639915720854338560536513177940772750676) (4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (218335284688908248449858785997257505244146425240489569631420193293602807166103291110632762935356843639915720854338560536513177940772750676 : Int) * (4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415 : Int) = (436670569377816496899717571994515010488292850480979139262840386587205614332206582221265525870713687279831441708677121073026355881545501352 : Int) * 1 * 4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogH0)) = N3.frac (436670569377816496899717571994515010488292850480979139262840386587205614332206582221265525870713687279831441708677121073026355881545501352) (4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (22343557666209120981220393198414158606213551323242901548550991585542275715154829225123705376377981934615741218003734323586811306997003922114355094561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (51473261284781871129645303712365886915057990376380622001156636610569865456024202749200099711055470416002490808876411442745413422719892935665070129109550964901913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104694981881 : Int) * (1734244767802372068586069583838810114416114327413078174143839530206394197055732677364475126773481179488194933790782216574397482492961 : Int) * (51473261284781871129645303712365886915057990376380622001156636610569865456024202749200099711055470416002490808876411442745413422719892935665070129109550964901913 : Int) = (181566724542288395909439044369009435353394626402936721044425842302729992651093476203853342230624790077811077446621938809073562318092566605039641 : Int) * 2303718237433 * 22343557666209120981220393198414158606213551323242901548550991585542275715154829225123705376377981934615741218003734323586811306997003922114355094561 := rfl
  have hBridge31 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogP6) = N3.frac (181566724542288395909439044369009435353394626402936721044425842302729992651093476203853342230624790077811077446621938809073562318092566605039641) (51473261284781871129645303712365886915057990376380622001156636610569865456024202749200099711055470416002490808876411442745413422719892935665070129109550964901913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2303718237433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (104694981881 : Int) * (104694981881 : Int) * (5307117717481408162429489 : Int) = (10961039231062918298161 : Int) * 2303718237433 * 2303718237433 := rfl
  have hBridge36 : (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) = N3.frac (10961039231062918298161) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G037082P03LogY ^ 2) = (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogY) := pow_two q11EdgeS004G037082P03LogY
  have hBridge38 : (q11EdgeS004G037082P03LogY ^ 2) = N3.frac (10961039231062918298161) (5307117717481408162429489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5307117717481408162429489 - (10961039231062918298161 : Int) * 1) * (5307117717481408162429489 : Int) = (5296156678250345244131328 : Int) * 1 * 5307117717481408162429489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G037082P03LogY ^ 2)) = N3.frac (5296156678250345244131328) (5307117717481408162429489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (51473261284781871129645303712365886915057990376380622001156636610569865456024202749200099711055470416002490808876411442745413422719892935665070129109550964901913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5307117717481408162429489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (51366951143132893722424997555816089745021778035428542647194790892596040569145792436299646173071808715012107509468844044304586659363114673156983637544371042123776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5296156678250345244131328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (181566724542288395909439044369009435353394626402936721044425842302729992651093476203853342230624790077811077446621938809073562318092566605039641 : Int) * 5307117717481408162429489 * (51366951143132893722424997555816089745021778035428542647194790892596040569145792436299646173071808715012107509468844044304586659363114673156983637544371042123776 : Int) = (181566724542288395909439044369009435353394626402936721044425842302729992651093476203853342230624790077811077446621938809073562318092566605039641 : Int) * 51473261284781871129645303712365886915057990376380622001156636610569865456024202749200099711055470416002490808876411442745413422719892935665070129109550964901913 * (5296156678250345244131328 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogP6) / ((1 : Rat) - (q11EdgeS004G037082P03LogY ^ 2))) = N3.frac (181566724542288395909439044369009435353394626402936721044425842302729992651093476203853342230624790077811077446621938809073562318092566605039641) (51366951143132893722424997555816089745021778035428542647194790892596040569145792436299646173071808715012107509468844044304586659363114673156983637544371042123776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51366951143132893722424997555816089745021778035428542647194790892596040569145792436299646173071808715012107509468844044304586659363114673156983637544371042123776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25683475571566446861212498777908044872510889017714271323597395446298020284572896218149823086535904357506053754734422022152293329681557336578491818772185521061888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (181566724542288395909439044369009435353394626402936721044425842302729992651093476203853342230624790077811077446621938809073562318092566605039641 : Int) * (25683475571566446861212498777908044872510889017714271323597395446298020284572896218149823086535904357506053754734422022152293329681557336578491818772185521061888 : Int) = (181566724542288395909439044369009435353394626402936721044425842302729992651093476203853342230624790077811077446621938809073562318092566605039641 : Int) * 1 * 51366951143132893722424997555816089745021778035428542647194790892596040569145792436299646173071808715012107509468844044304586659363114673156983637544371042123776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogP6) / ((1 : Rat) - (q11EdgeS004G037082P03LogY ^ 2)))) = N3.frac (181566724542288395909439044369009435353394626402936721044425842302729992651093476203853342230624790077811077446621938809073562318092566605039641) (25683475571566446861212498777908044872510889017714271323597395446298020284572896218149823086535904357506053754734422022152293329681557336578491818772185521061888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G037082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G037082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G037082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G037082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((602103304829 : Int) * 1099511627776 - (1204206609657 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G037082P03LogUp - q11EdgeS004G037082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1204206609657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1204206609657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1204206609657 : Int) = (1 : Int) * 1099511627776 * (1204206609657 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G037082P03LogUp - q11EdgeS004G037082P03LogDown) / q11EdgeS004G037082P03LogDown) = N3.frac (1) (1204206609657) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (25683475571566446861212498777908044872510889017714271323597395446298020284572896218149823086535904357506053754734422022152293329681557336578491818772185521061888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((436670569377816496899717571994515010488292850480979139262840386587205614332206582221265525870713687279831441708677121073026355881545501352 : Int) * 25683475571566446861212498777908044872510889017714271323597395446298020284572896218149823086535904357506053754734422022152293329681557336578491818772185521061888 - (181566724542288395909439044369009435353394626402936721044425842302729992651093476203853342230624790077811077446621938809073562318092566605039641 : Int) * 4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415) * (4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520 : Int) = (385445958700950560943133948334336570970176471972067013436571122535034765806227190048651576112071570631853437646499012326712107097548972800216813773773239750051811 : Int) * 4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415 * 25683475571566446861212498777908044872510889017714271323597395446298020284572896218149823086535904357506053754734422022152293329681557336578491818772185521061888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogP6) / ((1 : Rat) - (q11EdgeS004G037082P03LogY ^ 2))))) = N3.frac (385445958700950560943133948334336570970176471972067013436571122535034765806227190048651576112071570631853437646499012326712107097548972800216813773773239750051811) (4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G037082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (404145571642729161462789754710657825848035496513638951148373627532880148597195422744247513702242299937105071023099864354622688235994049123330225953808842752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((385445958700950560943133948334336570970176471972067013436571122535034765806227190048651576112071570631853437646499012326712107097548972800216813773773239750051811 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520) * (404145571642729161462789754710657825848035496513638951148373627532880148597195422744247513702242299937105071023099864354622688235994049123330225953808842752000000000000000000000 : Int) = (316891354637513172482647789549922542979433016076808244231975428659941499107981426093419514284491052921044328241245809910982946717628435367222696554328315953119260811283820217459 : Int) * 4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogP6) / ((1 : Rat) - (q11EdgeS004G037082P03LogY ^ 2))))) + ((q11EdgeS004G037082P03LogK : Rat) * L2.lo)) = N3.frac (316891354637513172482647789549922542979433016076808244231975428659941499107981426093419514284491052921044328241245809910982946717628435367222696554328315953119260811283820217459) (404145571642729161462789754710657825848035496513638951148373627532880148597195422744247513702242299937105071023099864354622688235994049123330225953808842752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (25683475571566446861212498777908044872510889017714271323597395446298020284572896218149823086535904357506053754734422022152293329681557336578491818772185521061888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((436670569377816496899717571994515010488292850480979139262840386587205614332206582221265525870713687279831441708677121073026355881545501352 : Int) * 25683475571566446861212498777908044872510889017714271323597395446298020284572896218149823086535904357506053754734422022152293329681557336578491818772185521061888 + (181566724542288395909439044369009435353394626402936721044425842302729992651093476203853342230624790077811077446621938809073562318092566605039641 : Int) * 4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415) * (4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520 : Int) = (385445958700950620860153047289507221085061113745180680056797835504152710466755149949549150972918717903456373752679738004367664482788779794492378744320219413133341 : Int) * 4800960840201352645669449087944228943044937475427372909091003721218977296186514191834074331826781849604203728857848285367384227292306481415 * 25683475571566446861212498777908044872510889017714271323597395446298020284572896218149823086535904357506053754734422022152293329681557336578491818772185521061888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogP6) / ((1 : Rat) - (q11EdgeS004G037082P03LogY ^ 2))))) = N3.frac (385445958700950620860153047289507221085061113745180680056797835504152710466755149949549150972918717903456373752679738004367664482788779794492378744320219413133341) (4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1204206609657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((385445958700950620860153047289507221085061113745180680056797835504152710466755149949549150972918717903456373752679738004367664482788779794492378744320219413133341 : Int) * 1204206609657 + (1 : Int) * 4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520) * (4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520 : Int) = (385445958704469762372352128534198567834340258906962380855146698696514053113445250641463831970493923367115736736099718046533545625160208590445306653881607240988701 : Int) * 4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520 * 1204206609657 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogP6) / ((1 : Rat) - (q11EdgeS004G037082P03LogY ^ 2))))) + ((q11EdgeS004G037082P03LogUp - q11EdgeS004G037082P03LogDown) / q11EdgeS004G037082P03LogDown)) = N3.frac (385445958704469762372352128534198567834340258906962380855146698696514053113445250641463831970493923367115736736099718046533545625160208590445306653881607240988701) (4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G037082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (404145571642729161462789754710657825848035496513638951148373627532880148597195422744247513702242299937105071023099864354622688235994049123330225953808842752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((385445958704469762372352128534198567834340258906962380855146698696514053113445250641463831970493923367115736736099718046533545625160208590445306653881607240988701 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520) * (404145571642729161462789754710657825848035496513638951148373627532880148597195422744247513702242299937105071023099864354622688235994049123330225953808842752000000000000000000000 : Int) = (316891354637848789684782489721314074026897753895836163507501463286845237327777762347677806406891039246428184051304320685481880261514850412377613439657164262776580943548664216461 : Int) * 4237773469308463732100062298354827403964296687922854768393570248639173346954527875994720809278424218988498869531179633655128399397456960535451150097410610975211520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogP6) / ((1 : Rat) - (q11EdgeS004G037082P03LogY ^ 2))))) + ((q11EdgeS004G037082P03LogUp - q11EdgeS004G037082P03LogDown) / q11EdgeS004G037082P03LogDown)) + ((q11EdgeS004G037082P03LogK : Rat) * L2.hi)) = N3.frac (316891354637848789684782489721314074026897753895836163507501463286845237327777762347677806406891039246428184051304320685481880261514850412377613439657164262776580943548664216461) (404145571642729161462789754710657825848035496513638951148373627532880148597195422744247513702242299937105071023099864354622688235994049123330225953808842752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (404145571642729161462789754710657825848035496513638951148373627532880148597195422744247513702242299937105071023099864354622688235994049123330225953808842752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (862129276214 : Int) * 404145571642729161462789754710657825848035496513638951148373627532880148597195422744247513702242299937105071023099864354622688235994049123330225953808842752000000000000000000000 ≤ (316891354637513172482647789549922542979433016076808244231975428659941499107981426093419514284491052921044328241245809910982946717628435367222696554328315953119260811283820217459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194419741491849480569589255852013033084940725250406885760055052241452556737668172800839995294516346770477146671896971716195211451186481875337693648287458344559515630083384541184 rfl
  have hInt114 : (316891354637513172482647789549922542979433016076808244231975428659941499107981426093419514284491052921044328241245809910982946717628435367222696554328315953119260811283820217459 : Int) * 1099511627776 < ((862129276214 : Int)+1) * 404145571642729161462789754710657825848035496513638951148373627532880148597195422744247513702242299937105071023099864354622688235994049123330225953808842752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209725830150879680893200498858644792763094771263232065388318575291427591859527249943407518407725953166627924351202892638427476784807567247992532305521384407440484369916615458815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogP6) / ((1 : Rat) - (q11EdgeS004G037082P03LogY ^ 2))))) + ((q11EdgeS004G037082P03LogK : Rat) * L2.lo))) = N3.frac (862129276214) 1099511627776 := root129_rdn_cert (862129276214 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (404145571642729161462789754710657825848035496513638951148373627532880148597195422744247513702242299937105071023099864354622688235994049123330225953808842752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((862129276216 : Int)-1) * 404145571642729161462789754710657825848035496513638951148373627532880148597195422744247513702242299937105071023099864354622688235994049123330225953808842752000000000000000000000 < (316891354637848789684782489721314074026897753895836163507501463286845237327777762347677806406891039246428184051304320685481880261514850412377613439657164262776580943548664216461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159289186077871326567207990160151404597360857360724905905151477616226550261050133102319277975218136582080331120553998976173062766611639429917405697184774973013758511477724020735 rfl
  have hInt118 : (316891354637848789684782489721314074026897753895836163507501463286845237327777762347677806406891039246428184051304320685481880261514850412377613439657164262776580943548664216461 : Int) * 1099511627776 ≤ (862129276216 : Int) * 404145571642729161462789754710657825848035496513638951148373627532880148597195422744247513702242299937105071023099864354622688235994049123330225953808842752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244856385564857834895581764550506421250674639152914045243222149916653598336145289641928235727024163355024739902545865378449625469382409693412820256624067778986241488522275979264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogP6) / ((1 : Rat) - (q11EdgeS004G037082P03LogY ^ 2))))) + ((q11EdgeS004G037082P03LogUp - q11EdgeS004G037082P03LogDown) / q11EdgeS004G037082P03LogDown)) + ((q11EdgeS004G037082P03LogK : Rat) * L2.hi))) = N3.frac (862129276216) 1099511627776 := root129_rup_cert (862129276216 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G037082P03LogPositive.lo = N3.frac (431064638107) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G037082P03LogPositive.hi = N3.frac (107766159527) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (862129276214 : Int) * 549755813888 = (431064638107 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogP6) / ((1 : Rat) - (q11EdgeS004G037082P03LogY ^ 2))))) + ((q11EdgeS004G037082P03LogK : Rat) * L2.lo))) = q11EdgeS004G037082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (862129276216 : Int) * 137438953472 = (107766159527 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P03LogY * q11EdgeS004G037082P03LogP6) / ((1 : Rat) - (q11EdgeS004G037082P03LogY ^ 2))))) + ((q11EdgeS004G037082P03LogUp - q11EdgeS004G037082P03LogDown) / q11EdgeS004G037082P03LogDown)) + ((q11EdgeS004G037082P03LogK : Rat) * L2.hi))) = q11EdgeS004G037082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G037082P03LogValue : QI := ⟨((431064638107 : Rat) / 549755813888), ((107766159527 : Rat) / 137438953472)⟩
theorem q11EdgeS004G037082P03LogValue_exact : logI q11EdgeS004G037082P03LogArgument = q11EdgeS004G037082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082P03LogArgument q11EdgeS004G037082P03LogK q11EdgeS004G037082P03LogPositive q11EdgeS004G037082P03LogValue q11EdgeS004G037082P03LogK_exact q11EdgeS004G037082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P03LogArgument = N3.frac (6614869437274286367662942311133451855063201) (3019882885616425601468633882846059126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3019882885616425601468633882846059126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3019882885616425601468633882846059126562499 rfl
  have hInt7 : (0 : Int) * 3019882885616425601468633882846059126562500 < (6614869437274286367662942311133451855063201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6614869437274286367662942311133451855063200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P03LogPositive.lo = N3.frac (431064638107) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G037082P03LogPositive.hi = N3.frac (107766159527) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G037082P03LogValue.lo = N3.frac (431064638107) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G037082P03LogValue.hi = N3.frac (107766159527) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (431064638107 : Int) * 549755813888 = (431064638107 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G037082P03LogPositive.lo = q11EdgeS004G037082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (107766159527 : Int) * 137438953472 = (107766159527 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G037082P03LogPositive.hi = q11EdgeS004G037082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082P03AtanMagnitude : Rat := ((616207383529107916133 : Rat) / 596048616737500000000)
def q11EdgeS004G037082P03AtanReduced : Rat := ((596048616737500000000 : Rat) / 616207383529107916133)
def q11EdgeS004G037082P03AtanRatio : Rat := ((535572316362676251601 : Rat) / 4252975384328931664532)
def q11EdgeS004G037082P03AtanDown : Rat := ((138460239277 : Rat) / 1099511627776)
def q11EdgeS004G037082P03AtanUp : Rat := ((69230119639 : Rat) / 549755813888)
def q11EdgeS004G037082P03AtanIndex : Nat := 3
theorem q11EdgeS004G037082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082P03AtanArgument = q11EdgeS004G037082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082P03AtanArgument = N3.frac (616207383529107916133) (596048616737500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596048616737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596048616737499999999 rfl
  have hInt5 : (0 : Int) * 596048616737500000000 ≤ (616207383529107916133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616207383529107916133 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P03AtanMagnitude = N3.frac (616207383529107916133) (596048616737500000000) := rfl
  have hInt8 : (596048616737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (596048616737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (616207383529107916133 : Int) * 596048616737500000000 = (616207383529107916133 : Int) * 596048616737500000000 := rfl
  have hBridge11 : q11EdgeS004G037082P03AtanArgument = q11EdgeS004G037082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082P03AtanMagnitude = q11EdgeS004G037082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G037082P03AtanMagnitude = N3.frac (616207383529107916133) (596048616737500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (596048616737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596048616737499999999 rfl
  have hInt5 : (1 : Int) * 596048616737500000000 < (616207383529107916133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20158766791607916132 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G037082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (596048616737500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (616207383529107916133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (616207383529107916133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 596048616737500000000 * (616207383529107916133 : Int) = (596048616737500000000 : Int) * 1 * (616207383529107916133 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G037082P03AtanMagnitude) = N3.frac (596048616737500000000) (616207383529107916133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G037082P03AtanReduced = N3.frac (596048616737500000000) (616207383529107916133) := rfl
  have hInt14 : (616207383529107916133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (616207383529107916133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596048616737500000000 : Int) * 616207383529107916133 = (596048616737500000000 : Int) * 616207383529107916133 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G037082P03AtanMagnitude) = q11EdgeS004G037082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G037082P03AtanIndex_exact : atIdx q11EdgeS004G037082P03AtanReduced = q11EdgeS004G037082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G037082P03AtanReduced = N3.frac (596048616737500000000) (616207383529107916133) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (616207383529107916133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616207383529107916132 rfl
  have hInt12 : (1 : Int) * 616207383529107916133 ≤ (596048616737500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4152181550370892083867 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (616207383529107916133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616207383529107916132 rfl
  have hInt24 : (3 : Int) * 616207383529107916133 ≤ (596048616737500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2919766783312676251601 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (616207383529107916133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616207383529107916132 rfl
  have hInt36 : (5 : Int) * 616207383529107916133 ≤ (596048616737500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1687352016254460419335 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G037082P03AtanIndex]
theorem q11EdgeS004G037082P03AtanRatio_exact : (q11EdgeS004G037082P03AtanReduced - (q11EdgeS004G037082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082P03AtanReduced * ((q11EdgeS004G037082P03AtanIndex : Rat) / 4)) = q11EdgeS004G037082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G037082P03AtanReduced = N3.frac (596048616737500000000) (616207383529107916133) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G037082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G037082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G037082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (616207383529107916133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2464829534116431664532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((596048616737500000000 : Int) * 4 - (3 : Int) * 616207383529107916133) * (2464829534116431664532 : Int) = (535572316362676251601 : Int) * 616207383529107916133 * 4 := rfl
  have hBridge16 : (q11EdgeS004G037082P03AtanReduced - ((q11EdgeS004G037082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (535572316362676251601) (2464829534116431664532) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (616207383529107916133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (616207383529107916133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (596048616737500000000 : Int) * (3 : Int) * (616207383529107916133 : Int) = (447036462553125000000 : Int) * 616207383529107916133 * 4 := rfl
  have hBridge22 : (q11EdgeS004G037082P03AtanReduced * ((q11EdgeS004G037082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (447036462553125000000) (616207383529107916133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (616207383529107916133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (616207383529107916133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 616207383529107916133 + (447036462553125000000 : Int) * 1) * (616207383529107916133 : Int) = (1063243846082232916133 : Int) * 1 * 616207383529107916133 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082P03AtanReduced * ((q11EdgeS004G037082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1063243846082232916133) (616207383529107916133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2464829534116431664532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (616207383529107916133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4252975384328931664532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1063243846082232916133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (535572316362676251601 : Int) * 616207383529107916133 * (4252975384328931664532 : Int) = (535572316362676251601 : Int) * 2464829534116431664532 * (1063243846082232916133 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P03AtanReduced - ((q11EdgeS004G037082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P03AtanReduced * ((q11EdgeS004G037082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (535572316362676251601) (4252975384328931664532) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082P03AtanRatio = N3.frac (535572316362676251601) (4252975384328931664532) := rfl
  have hInt35 : (4252975384328931664532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4252975384328931664532 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (535572316362676251601 : Int) * 4252975384328931664532 = (535572316362676251601 : Int) * 4252975384328931664532 := rfl
  have hBridge38 : ((q11EdgeS004G037082P03AtanReduced - ((q11EdgeS004G037082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P03AtanReduced * ((q11EdgeS004G037082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082P03AtanDown_exact : rdn q11EdgeS004G037082P03AtanRatio = q11EdgeS004G037082P03AtanDown := by
  have hBridge1 : q11EdgeS004G037082P03AtanRatio = N3.frac (535572316362676251601) (4252975384328931664532) := rfl
  have hInt2 : 0 < (4252975384328931664532 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (138460239277 : Int) * 4252975384328931664532 ≤ (535572316362676251601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2314090624631021846012 rfl
  have hInt4 : (535572316362676251601 : Int) * 1099511627776 < ((138460239277 : Int)+1) * 4252975384328931664532 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1938884759697909818519 rfl
  have hBridge5 : (rdn q11EdgeS004G037082P03AtanRatio) = N3.frac (138460239277) 1099511627776 := root129_rdn_cert (138460239277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138460239277 : Int) * 1099511627776 = (138460239277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082P03AtanRatio) = q11EdgeS004G037082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082P03AtanUp_exact : rup q11EdgeS004G037082P03AtanRatio = q11EdgeS004G037082P03AtanUp := by
  have hBridge1 : q11EdgeS004G037082P03AtanRatio = N3.frac (535572316362676251601) (4252975384328931664532) := rfl
  have hInt2 : 0 < (4252975384328931664532 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((138460239278 : Int)-1) * 4252975384328931664532 < (535572316362676251601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2314090624631021846011 rfl
  have hInt4 : (535572316362676251601 : Int) * 1099511627776 ≤ (138460239278 : Int) * 4252975384328931664532 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1938884759697909818520 rfl
  have hBridge5 : (rup q11EdgeS004G037082P03AtanRatio) = N3.frac (138460239278) 1099511627776 := root129_rup_cert (138460239278 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P03AtanUp = N3.frac (69230119639) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138460239278 : Int) * 549755813888 = (69230119639 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082P03AtanRatio) = q11EdgeS004G037082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082P03AtanH0 : Rat := ((8900644122428778196905531296231985165683346770357836226138860397731726043626412342316666592094400634313314936006942113039853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G037082P03AtanH1 : Rat := ((2443853938015142641290638070727185471090205934137255888949363061326782085162974697464814198013666203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G037082P03AtanH2 : Rat := ((1210724557393222185957222919530075826259903351576321575899860177938947728413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G037082P03AtanH3 : Rat := ((142927218344343905551035347367416620690289329021999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G037082P03AtanH4 : Rat := ((13125642875015124080423375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G037082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P03AtanP1 : Rat := ((19171237860644093482729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G037082P03AtanP2 : Rat := ((367536361109393518323361778254373972621287441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G037082P03AtanP3 : Rat := ((7046127001263764394975929707121051779075131580944972581237478106489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G037082P03AtanP4 : Rat := ((135082976737534512295077360383366773585209809541471955912606649088795688627769388344328481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G037082P03AtanP5 : Rat := ((2589707877959126990112301677171436051994625192525934189191756888943688767793708734636412735464843290382076304649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G037082P03AtanP6 : Rat := ((49647905717938288851754225764904348084643945087790506627144443561803832997401516135686777597037163137864475804736202207279600823907121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G037082P03AtanH6_exact : hsum (-q11EdgeS004G037082P03AtanDown ^ 2) 6 0 = q11EdgeS004G037082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge8 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (-19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082P03AtanH5_exact : hsum (-q11EdgeS004G037082P03AtanDown ^ 2) 5 1 = q11EdgeS004G037082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge8 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (-19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19171237860644093482729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH6)) = q11EdgeS004G037082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P03AtanDown ^ 2) 5 0 q11EdgeS004G037082P03AtanH6 q11EdgeS004G037082P03AtanH5 q11EdgeS004G037082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8d6c4b87b96a2cd5 : q11EdgeS004G037082P03AtanH4 = N3.frac (13125642875015124080423375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanH4_exact : hsum (-q11EdgeS004G037082P03AtanDown ^ 2) 4 2 = q11EdgeS004G037082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge8 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (-19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P03AtanH4 = N3.frac (13125642875015124080423375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d6c4b87b96a2cd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19171237860644093482729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-19171237860644093482729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH5) = N3.frac (-19171237860644093482729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-19171237860644093482729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13125642875015124080423375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH5)) = N3.frac (13125642875015124080423375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13125642875015124080423375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13125642875015124080423375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH5)) = q11EdgeS004G037082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P03AtanDown ^ 2) 4 1 q11EdgeS004G037082P03AtanH5 q11EdgeS004G037082P03AtanH4 q11EdgeS004G037082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8019e2947e3d1e6 : q11EdgeS004G037082P03AtanH3 = N3.frac (142927218344343905551035347367416620690289329021999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanH3_exact : hsum (-q11EdgeS004G037082P03AtanDown ^ 2) 3 3 = q11EdgeS004G037082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge8 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (-19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P03AtanH3 = N3.frac (142927218344343905551035347367416620690289329021999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8019e2947e3d1e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P03AtanH4 = N3.frac (13125642875015124080423375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d6c4b87b96a2cd5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-19171237860644093482729 : Int) * (13125642875015124080423375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-251634821630783335875635867356485465092570390375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH4) = N3.frac (-251634821630783335875635867356485465092570390375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-251634821630783335875635867356485465092570390375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142927218344343905551035347367416620690289329021999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH4)) = N3.frac (142927218344343905551035347367416620690289329021999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142927218344343905551035347367416620690289329021999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142927218344343905551035347367416620690289329021999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH4)) = q11EdgeS004G037082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P03AtanDown ^ 2) 3 2 q11EdgeS004G037082P03AtanH4 q11EdgeS004G037082P03AtanH3 q11EdgeS004G037082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_41163702ee78e9f8 : q11EdgeS004G037082P03AtanH2 = N3.frac (1210724557393222185957222919530075826259903351576321575899860177938947728413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanH2_exact : hsum (-q11EdgeS004G037082P03AtanDown ^ 2) 2 4 = q11EdgeS004G037082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge8 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (-19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P03AtanH2 = N3.frac (1210724557393222185957222919530075826259903351576321575899860177938947728413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41163702ee78e9f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P03AtanH3 = N3.frac (142927218344343905551035347367416620690289329021999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8019e2947e3d1e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19171237860644093482729 : Int) * (142927218344343905551035347367416620690289329021999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2740091699639630888800449696953341041708597791696472415682583911367555271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH3) = N3.frac (-2740091699639630888800449696953341041708597791696472415682583911367555271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2740091699639630888800449696953341041708597791696472415682583911367555271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1210724557393222185957222919530075826259903351576321575899860177938947728413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH3)) = N3.frac (1210724557393222185957222919530075826259903351576321575899860177938947728413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1210724557393222185957222919530075826259903351576321575899860177938947728413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1210724557393222185957222919530075826259903351576321575899860177938947728413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH3)) = q11EdgeS004G037082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P03AtanDown ^ 2) 2 3 q11EdgeS004G037082P03AtanH3 q11EdgeS004G037082P03AtanH2 q11EdgeS004G037082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b7713c93c5dd4c14 : q11EdgeS004G037082P03AtanH1 = N3.frac (2443853938015142641290638070727185471090205934137255888949363061326782085162974697464814198013666203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanH1_exact : hsum (-q11EdgeS004G037082P03AtanDown ^ 2) 1 5 = q11EdgeS004G037082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge8 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (-19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P03AtanH1 = N3.frac (2443853938015142641290638070727185471090205934137255888949363061326782085162974697464814198013666203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b7713c93c5dd4c14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P03AtanH2 = N3.frac (1210724557393222185957222919530075826259903351576321575899860177938947728413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41163702ee78e9f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19171237860644093482729 : Int) * (1210724557393222185957222919530075826259903351576321575899860177938947728413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-23211088473508503875611999898647221275917789184678060339469995707881698113665137811707012398079077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH2) = N3.frac (-23211088473508503875611999898647221275917789184678060339469995707881698113665137811707012398079077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-23211088473508503875611999898647221275917789184678060339469995707881698113665137811707012398079077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2443853938015142641290638070727185471090205934137255888949363061326782085162974697464814198013666203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH2)) = N3.frac (2443853938015142641290638070727185471090205934137255888949363061326782085162974697464814198013666203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2443853938015142641290638070727185471090205934137255888949363061326782085162974697464814198013666203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2443853938015142641290638070727185471090205934137255888949363061326782085162974697464814198013666203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH2)) = q11EdgeS004G037082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P03AtanDown ^ 2) 1 4 q11EdgeS004G037082P03AtanH2 q11EdgeS004G037082P03AtanH1 q11EdgeS004G037082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_353685e3203f2b36 : q11EdgeS004G037082P03AtanH0 = N3.frac (8900644122428778196905531296231985165683346770357836226138860397731726043626412342316666592094400634313314936006942113039853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanH0_exact : hsum (-q11EdgeS004G037082P03AtanDown ^ 2) 0 6 = q11EdgeS004G037082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge8 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (-19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P03AtanH0 = N3.frac (8900644122428778196905531296231985165683346770357836226138860397731726043626412342316666592094400634313314936006942113039853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_353685e3203f2b36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P03AtanH1 = N3.frac (2443853938015142641290638070727185471090205934137255888949363061326782085162974697464814198013666203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b7713c93c5dd4c14
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19171237860644093482729 : Int) * (2443853938015142641290638070727185471090205934137255888949363061326782085162974697464814198013666203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-46851705142360066252228634758450978869083801795423245819374272681617966661942397075054557021276951612089554878627951507987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH1) = N3.frac (-46851705142360066252228634758450978869083801795423245819374272681617966661942397075054557021276951612089554878627951507987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-46851705142360066252228634758450978869083801795423245819374272681617966661942397075054557021276951612089554878627951507987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8900644122428778196905531296231985165683346770357836226138860397731726043626412342316666592094400634313314936006942113039853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH1)) = N3.frac (8900644122428778196905531296231985165683346770357836226138860397731726043626412342316666592094400634313314936006942113039853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8900644122428778196905531296231985165683346770357836226138860397731726043626412342316666592094400634313314936006942113039853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8900644122428778196905531296231985165683346770357836226138860397731726043626412342316666592094400634313314936006942113039853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P03AtanDown ^ 2)) * q11EdgeS004G037082P03AtanH1)) = q11EdgeS004G037082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P03AtanDown ^ 2) 0 5 q11EdgeS004G037082P03AtanH1 q11EdgeS004G037082P03AtanH0 q11EdgeS004G037082P03AtanH1_exact hBridge33
theorem q11EdgeS004G037082P03AtanP0_exact : (q11EdgeS004G037082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G037082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0412104615959944 : q11EdgeS004G037082P03AtanP1 = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanP1_exact : (q11EdgeS004G037082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G037082P03AtanP1 = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0412104615959944
  have hBridge2 : q11EdgeS004G037082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge10 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19171237860644093482729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P03AtanP0 * (q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19171237860644093482729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (19171237860644093482729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P03AtanP0 * (q11EdgeS004G037082P03AtanDown ^ 2)) = q11EdgeS004G037082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P03AtanDown ^ 2) 0 q11EdgeS004G037082P03AtanP0 q11EdgeS004G037082P03AtanP1 q11EdgeS004G037082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_28602f90b6726ff1 : q11EdgeS004G037082P03AtanP2 = N3.frac (367536361109393518323361778254373972621287441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanP2_exact : (q11EdgeS004G037082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G037082P03AtanP2 = N3.frac (367536361109393518323361778254373972621287441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28602f90b6726ff1
  have hBridge2 : q11EdgeS004G037082P03AtanP1 = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0412104615959944
  have hBridge3 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge10 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19171237860644093482729 : Int) * (19171237860644093482729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (367536361109393518323361778254373972621287441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P03AtanP1 * (q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (367536361109393518323361778254373972621287441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (367536361109393518323361778254373972621287441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (367536361109393518323361778254373972621287441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P03AtanP1 * (q11EdgeS004G037082P03AtanDown ^ 2)) = q11EdgeS004G037082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P03AtanDown ^ 2) 1 q11EdgeS004G037082P03AtanP1 q11EdgeS004G037082P03AtanP2 q11EdgeS004G037082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3ff6a648d396ed66 : q11EdgeS004G037082P03AtanP3 = N3.frac (7046127001263764394975929707121051779075131580944972581237478106489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanP3_exact : (q11EdgeS004G037082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G037082P03AtanP3 = N3.frac (7046127001263764394975929707121051779075131580944972581237478106489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ff6a648d396ed66
  have hBridge2 : q11EdgeS004G037082P03AtanP2 = N3.frac (367536361109393518323361778254373972621287441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_28602f90b6726ff1
  have hBridge3 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge10 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (367536361109393518323361778254373972621287441 : Int) * (19171237860644093482729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7046127001263764394975929707121051779075131580944972581237478106489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P03AtanP2 * (q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (7046127001263764394975929707121051779075131580944972581237478106489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7046127001263764394975929707121051779075131580944972581237478106489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7046127001263764394975929707121051779075131580944972581237478106489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P03AtanP2 * (q11EdgeS004G037082P03AtanDown ^ 2)) = q11EdgeS004G037082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P03AtanDown ^ 2) 2 q11EdgeS004G037082P03AtanP2 q11EdgeS004G037082P03AtanP3 q11EdgeS004G037082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bcb3e1271a57d5e8 : q11EdgeS004G037082P03AtanP4 = N3.frac (135082976737534512295077360383366773585209809541471955912606649088795688627769388344328481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanP4_exact : (q11EdgeS004G037082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G037082P03AtanP4 = N3.frac (135082976737534512295077360383366773585209809541471955912606649088795688627769388344328481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bcb3e1271a57d5e8
  have hBridge2 : q11EdgeS004G037082P03AtanP3 = N3.frac (7046127001263764394975929707121051779075131580944972581237478106489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ff6a648d396ed66
  have hBridge3 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge10 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7046127001263764394975929707121051779075131580944972581237478106489 : Int) * (19171237860644093482729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (135082976737534512295077360383366773585209809541471955912606649088795688627769388344328481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P03AtanP3 * (q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (135082976737534512295077360383366773585209809541471955912606649088795688627769388344328481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135082976737534512295077360383366773585209809541471955912606649088795688627769388344328481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (135082976737534512295077360383366773585209809541471955912606649088795688627769388344328481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P03AtanP3 * (q11EdgeS004G037082P03AtanDown ^ 2)) = q11EdgeS004G037082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P03AtanDown ^ 2) 3 q11EdgeS004G037082P03AtanP3 q11EdgeS004G037082P03AtanP4 q11EdgeS004G037082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fce483470b734aaa : q11EdgeS004G037082P03AtanP5 = N3.frac (2589707877959126990112301677171436051994625192525934189191756888943688767793708734636412735464843290382076304649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanP5_exact : (q11EdgeS004G037082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G037082P03AtanP5 = N3.frac (2589707877959126990112301677171436051994625192525934189191756888943688767793708734636412735464843290382076304649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fce483470b734aaa
  have hBridge2 : q11EdgeS004G037082P03AtanP4 = N3.frac (135082976737534512295077360383366773585209809541471955912606649088795688627769388344328481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bcb3e1271a57d5e8
  have hBridge3 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge10 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135082976737534512295077360383366773585209809541471955912606649088795688627769388344328481 : Int) * (19171237860644093482729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2589707877959126990112301677171436051994625192525934189191756888943688767793708734636412735464843290382076304649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P03AtanP4 * (q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (2589707877959126990112301677171436051994625192525934189191756888943688767793708734636412735464843290382076304649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2589707877959126990112301677171436051994625192525934189191756888943688767793708734636412735464843290382076304649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2589707877959126990112301677171436051994625192525934189191756888943688767793708734636412735464843290382076304649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P03AtanP4 * (q11EdgeS004G037082P03AtanDown ^ 2)) = q11EdgeS004G037082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P03AtanDown ^ 2) 4 q11EdgeS004G037082P03AtanP4 q11EdgeS004G037082P03AtanP5 q11EdgeS004G037082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0ab9d00336acd422 : q11EdgeS004G037082P03AtanP6 = N3.frac (49647905717938288851754225764904348084643945087790506627144443561803832997401516135686777597037163137864475804736202207279600823907121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanP6_exact : (q11EdgeS004G037082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G037082P03AtanP6 = N3.frac (49647905717938288851754225764904348084643945087790506627144443561803832997401516135686777597037163137864475804736202207279600823907121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0ab9d00336acd422
  have hBridge2 : q11EdgeS004G037082P03AtanP5 = N3.frac (2589707877959126990112301677171436051994625192525934189191756888943688767793708734636412735464843290382076304649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fce483470b734aaa
  have hBridge3 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (138460239277 : Int) * (138460239277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19171237860644093482729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P03AtanDown ^ 2) = (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanDown) := pow_two q11EdgeS004G037082P03AtanDown
  have hBridge10 : (q11EdgeS004G037082P03AtanDown ^ 2) = N3.frac (19171237860644093482729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2589707877959126990112301677171436051994625192525934189191756888943688767793708734636412735464843290382076304649 : Int) * (19171237860644093482729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (49647905717938288851754225764904348084643945087790506627144443561803832997401516135686777597037163137864475804736202207279600823907121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P03AtanP5 * (q11EdgeS004G037082P03AtanDown ^ 2)) = N3.frac (49647905717938288851754225764904348084643945087790506627144443561803832997401516135686777597037163137864475804736202207279600823907121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49647905717938288851754225764904348084643945087790506627144443561803832997401516135686777597037163137864475804736202207279600823907121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (49647905717938288851754225764904348084643945087790506627144443561803832997401516135686777597037163137864475804736202207279600823907121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P03AtanP5 * (q11EdgeS004G037082P03AtanDown ^ 2)) = q11EdgeS004G037082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P03AtanDown ^ 2) 5 q11EdgeS004G037082P03AtanP5 q11EdgeS004G037082P03AtanP6 q11EdgeS004G037082P03AtanP5_exact hBridge19
def q11EdgeS004G037082P03AtanSeries : QI := ⟨((19368211549802378800635507637225819353396166694835555754550032442832738321074021999970986530668224869125042241791968298670176311721601314999795351867225026982523 : Rat) / (45045 * 2 ^ 520)), ((19368211549990636592158273673870952854158789294364786614079774793992774320300488949268195689987235147177476419084569599031483198244192199397811131046538315173253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G037082P03AtanShifted : QI := ⟨((11335512713788675320684524036302425474630707127411044993196991158400313155288939814286473768427687989537244007931776090779662241287219305917285547251572562797319289220605950859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11335512713806628982763131446918863878529738047466104572880837938004987837458811502419400285501041183438912988224992692206338327970102140544738098058956758725988140934948701301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G037082P03AtanPositive : QI := ⟨((11825860264653867947209837180946534578399694766465821985006944388667629316725890150189205662198846168047763837772860402203890887489629954862365673919658185417496778797197310859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11825860264671821609362169531529313837566097751467681166596590488754308925616899268160077352701723644611791268720487180009997819515775761189123320387597085111209222274171782261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G037082P03AtanValue : QI := ⟨((881836653605 : Rat) / 1099511627776), ((110229581701 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_bfccfd7066b74234 : q11EdgeS004G037082P03AtanSeries.lo = N3.frac (19368211549802378800635507637225819353396166694835555754550032442832738321074021999970986530668224869125042241791968298670176311721601314999795351867225026982523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac0b2eb7aa01be43 : q11EdgeS004G037082P03AtanSeries.hi = N3.frac (19368211549990636592158273673870952854158789294364786614079774793992774320300488949268195689987235147177476419084569599031483198244192199397811131046538315173253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanSeries_exact : atser q11EdgeS004G037082P03AtanRatio = q11EdgeS004G037082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082P03AtanRatio q11EdgeS004G037082P03AtanDown q11EdgeS004G037082P03AtanUp q11EdgeS004G037082P03AtanH0 q11EdgeS004G037082P03AtanP6 q11EdgeS004G037082P03AtanSeries
    q11EdgeS004G037082P03AtanDown_exact q11EdgeS004G037082P03AtanUp_exact q11EdgeS004G037082P03AtanH0_exact q11EdgeS004G037082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P03AtanDown = N3.frac (138460239277) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082P03AtanUp = N3.frac (69230119639) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082P03AtanH0 = N3.frac (8900644122428778196905531296231985165683346770357836226138860397731726043626412342316666592094400634313314936006942113039853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_353685e3203f2b36
  have hBridge7 : q11EdgeS004G037082P03AtanP6 = N3.frac (49647905717938288851754225764904348084643945087790506627144443561803832997401516135686777597037163137864475804736202207279600823907121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0ab9d00336acd422
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (138460239277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138460239277 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G037082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (138460239277 : Int) * (8900644122428778196905531296231985165683346770357836226138860397731726043626412342316666592094400634313314936006942113039853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1232385314910912311534300484241092634541230683037911174783165292498034176054725593714231688846422868398922162626579147904586028216906281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanH0) = N3.frac (1232385314910912311534300484241092634541230683037911174783165292498034176054725593714231688846422868398922162626579147904586028216906281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (138460239277 : Int) * (49647905717938288851754225764904348084643945087790506627144443561803832997401516135686777597037163137864475804736202207279600823907121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6874260905307671945533831680604534384817497286204722318843473878808380854555962043389767624810848694329999458721951687484189081319226315684191517 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanP6) = N3.frac (6874260905307671945533831680604534384817497286204722318843473878808380854555962043389767624810848694329999458721951687484189081319226315684191517) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6874260905307671945533831680604534384817497286204722318843473878808380854555962043389767624810848694329999458721951687484189081319226315684191517 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6874260905307671945533831680604534384817497286204722318843473878808380854555962043389767624810848694329999458721951687484189081319226315684191517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanP6) / (13 : Rat)) = N3.frac (6874260905307671945533831680604534384817497286204722318843473878808380854555962043389767624810848694329999458721951687484189081319226315684191517) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1232385314910912311534300484241092634541230683037911174783165292498034176054725593714231688846422868398922162626579147904586028216906281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6874260905307671945533831680604534384817497286204722318843473878808380854555962043389767624810848694329999458721951687484189081319226315684191517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19368211549802378800635507637225819353396166694835555754550032442832738321074021999970986530668224869125042241791968298670176311721601314999795351867225026982523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanH0) - ((q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanP6) / (13 : Rat))) = N3.frac (19368211549802378800635507637225819353396166694835555754550032442832738321074021999970986530668224869125042241791968298670176311721601314999795351867225026982523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1232385314910912311534300484241092634541230683037911174783165292498034176054725593714231688846422868398922162626579147904586028216906281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6874260905307671945533831680604534384817497286204722318843473878808380854555962043389767624810848694329999458721951687484189081319226315684191517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19368211549850017428709289803808368806942756118122341010743431168502323595054164079293059347628915958764981423243675194919119436915866745333337590234916474195333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanH0) + ((q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanP6) / (13 : Rat))) = N3.frac (19368211549850017428709289803808368806942756118122341010743431168502323595054164079293059347628915958764981423243675194919119436915866745333337590234916474195333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((69230119639 : Int) * 1099511627776 - (138460239277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G037082P03AtanUp - q11EdgeS004G037082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((19368211549850017428709289803808368806942756118122341010743431168502323595054164079293059347628915958764981423243675194919119436915866745333337590234916474195333 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19368211549990636592158273673870952854158789294364786614079774793992774320300488949268195689987235147177476419084569599031483198244192199397811131046538315173253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanH0) + ((q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P03AtanUp - q11EdgeS004G037082P03AtanDown)) = N3.frac (19368211549990636592158273673870952854158789294364786614079774793992774320300488949268195689987235147177476419084569599031483198244192199397811131046538315173253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G037082P03AtanSeries.lo = N3.frac (19368211549802378800635507637225819353396166694835555754550032442832738321074021999970986530668224869125042241791968298670176311721601314999795351867225026982523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfccfd7066b74234
  have hBridge52 : q11EdgeS004G037082P03AtanSeries.hi = N3.frac (19368211549990636592158273673870952854158789294364786614079774793992774320300488949268195689987235147177476419084569599031483198244192199397811131046538315173253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac0b2eb7aa01be43
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (19368211549802378800635507637225819353396166694835555754550032442832738321074021999970986530668224869125042241791968298670176311721601314999795351867225026982523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19368211549802378800635507637225819353396166694835555754550032442832738321074021999970986530668224869125042241791968298670176311721601314999795351867225026982523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanH0) - ((q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanP6) / (13 : Rat))) = q11EdgeS004G037082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (19368211549990636592158273673870952854158789294364786614079774793992774320300488949268195689987235147177476419084569599031483198244192199397811131046538315173253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19368211549990636592158273673870952854158789294364786614079774793992774320300488949268195689987235147177476419084569599031483198244192199397811131046538315173253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanH0) + ((q11EdgeS004G037082P03AtanDown * q11EdgeS004G037082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P03AtanUp - q11EdgeS004G037082P03AtanDown)) = q11EdgeS004G037082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a48b872075c582cd : q11EdgeS004G037082P03AtanShifted.lo = N3.frac (11335512713788675320684524036302425474630707127411044993196991158400313155288939814286473768427687989537244007931776090779662241287219305917285547251572562797319289220605950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d07f0a245463e897 : q11EdgeS004G037082P03AtanShifted.hi = N3.frac (11335512713806628982763131446918863878529738047466104572880837938004987837458811502419400285501041183438912988224992692206338327970102140544738098058956758725988140934948701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanShifted_exact : atanS q11EdgeS004G037082P03AtanReduced = q11EdgeS004G037082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082P03AtanReduced q11EdgeS004G037082P03AtanRatio q11EdgeS004G037082P03AtanIndex q11EdgeS004G037082P03AtanSeries q11EdgeS004G037082P03AtanShifted
    q11EdgeS004G037082P03AtanIndex_exact q11EdgeS004G037082P03AtanRatio_exact q11EdgeS004G037082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082P03AtanSeries.lo = N3.frac (19368211549802378800635507637225819353396166694835555754550032442832738321074021999970986530668224869125042241791968298670176311721601314999795351867225026982523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfccfd7066b74234
  have hBridge9 : q11EdgeS004G037082P03AtanSeries.hi = N3.frac (19368211549990636592158273673870952854158789294364786614079774793992774320300488949268195689987235147177476419084569599031483198244192199397811131046538315173253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac0b2eb7aa01be43
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19368211549802378800635507637225819353396166694835555754550032442832738321074021999970986530668224869125042241791968298670176311721601314999795351867225026982523 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11335512713788675320684524036302425474630707127411044993196991158400313155288939814286473768427687989537244007931776090779662241287219305917285547251572562797319289220605950859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G037082P03AtanSeries.lo) = N3.frac (11335512713788675320684524036302425474630707127411044993196991158400313155288939814286473768427687989537244007931776090779662241287219305917285547251572562797319289220605950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19368211549990636592158273673870952854158789294364786614079774793992774320300488949268195689987235147177476419084569599031483198244192199397811131046538315173253 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11335512713806628982763131446918863878529738047466104572880837938004987837458811502419400285501041183438912988224992692206338327970102140544738098058956758725988140934948701301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G037082P03AtanSeries.hi) = N3.frac (11335512713806628982763131446918863878529738047466104572880837938004987837458811502419400285501041183438912988224992692206338327970102140544738098058956758725988140934948701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082P03AtanShifted.lo = N3.frac (11335512713788675320684524036302425474630707127411044993196991158400313155288939814286473768427687989537244007931776090779662241287219305917285547251572562797319289220605950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a48b872075c582cd
  have hBridge21 : q11EdgeS004G037082P03AtanShifted.hi = N3.frac (11335512713806628982763131446918863878529738047466104572880837938004987837458811502419400285501041183438912988224992692206338327970102140544738098058956758725988140934948701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d07f0a245463e897
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11335512713788675320684524036302425474630707127411044993196991158400313155288939814286473768427687989537244007931776090779662241287219305917285547251572562797319289220605950859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11335512713788675320684524036302425474630707127411044993196991158400313155288939814286473768427687989537244007931776090779662241287219305917285547251572562797319289220605950859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G037082P03AtanSeries.lo) = q11EdgeS004G037082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (11335512713806628982763131446918863878529738047466104572880837938004987837458811502419400285501041183438912988224992692206338327970102140544738098058956758725988140934948701301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11335512713806628982763131446918863878529738047466104572880837938004987837458811502419400285501041183438912988224992692206338327970102140544738098058956758725988140934948701301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G037082P03AtanSeries.hi) = q11EdgeS004G037082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3ced2faf450a64d3 : q11EdgeS004G037082P03AtanPositive.lo = N3.frac (11825860264653867947209837180946534578399694766465821985006944388667629316725890150189205662198846168047763837772860402203890887489629954862365673919658185417496778797197310859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fcb4babf7b4c1cb : q11EdgeS004G037082P03AtanPositive.hi = N3.frac (11825860264671821609362169531529313837566097751467681166596590488754308925616899268160077352701723644611791268720487180009997819515775761189123320387597085111209222274171782261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P03AtanPositive_exact : atanP q11EdgeS004G037082P03AtanMagnitude = q11EdgeS004G037082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082P03AtanMagnitude q11EdgeS004G037082P03AtanReduced q11EdgeS004G037082P03AtanShifted q11EdgeS004G037082P03AtanPositive
    q11EdgeS004G037082P03AtanReduced_exact q11EdgeS004G037082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P03AtanMagnitude = N3.frac (616207383529107916133) (596048616737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596048616737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596048616737499999999 rfl
  have hInt7 : (1 : Int) * 596048616737500000000 < (616207383529107916133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20158766791607916132 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G037082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G037082P03AtanShifted.lo = N3.frac (11335512713788675320684524036302425474630707127411044993196991158400313155288939814286473768427687989537244007931776090779662241287219305917285547251572562797319289220605950859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a48b872075c582cd
  have hBridge24 : q11EdgeS004G037082P03AtanShifted.hi = N3.frac (11335512713806628982763131446918863878529738047466104572880837938004987837458811502419400285501041183438912988224992692206338327970102140544738098058956758725988140934948701301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d07f0a245463e897
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11335512713806628982763131446918863878529738047466104572880837938004987837458811502419400285501041183438912988224992692206338327970102140544738098058956758725988140934948701301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11825860264653867947209837180946534578399694766465821985006944388667629316725890150189205662198846168047763837772860402203890887489629954862365673919658185417496778797197310859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082P03AtanShifted.hi) = N3.frac (11825860264653867947209837180946534578399694766465821985006944388667629316725890150189205662198846168047763837772860402203890887489629954862365673919658185417496778797197310859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (11335512713788675320684524036302425474630707127411044993196991158400313155288939814286473768427687989537244007931776090779662241287219305917285547251572562797319289220605950859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11825860264671821609362169531529313837566097751467681166596590488754308925616899268160077352701723644611791268720487180009997819515775761189123320387597085111209222274171782261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082P03AtanShifted.lo) = N3.frac (11825860264671821609362169531529313837566097751467681166596590488754308925616899268160077352701723644611791268720487180009997819515775761189123320387597085111209222274171782261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G037082P03AtanPositive.lo = N3.frac (11825860264653867947209837180946534578399694766465821985006944388667629316725890150189205662198846168047763837772860402203890887489629954862365673919658185417496778797197310859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ced2faf450a64d3
  have hBridge46 : q11EdgeS004G037082P03AtanPositive.hi = N3.frac (11825860264671821609362169531529313837566097751467681166596590488754308925616899268160077352701723644611791268720487180009997819515775761189123320387597085111209222274171782261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fcb4babf7b4c1cb
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (11825860264653867947209837180946534578399694766465821985006944388667629316725890150189205662198846168047763837772860402203890887489629954862365673919658185417496778797197310859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11825860264653867947209837180946534578399694766465821985006944388667629316725890150189205662198846168047763837772860402203890887489629954862365673919658185417496778797197310859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082P03AtanShifted.hi) = q11EdgeS004G037082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (11825860264671821609362169531529313837566097751467681166596590488754308925616899268160077352701723644611791268720487180009997819515775761189123320387597085111209222274171782261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11825860264671821609362169531529313837566097751467681166596590488754308925616899268160077352701723644611791268720487180009997819515775761189123320387597085111209222274171782261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082P03AtanShifted.lo) = q11EdgeS004G037082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G037082P03AtanValue_exact : atanI q11EdgeS004G037082P03AtanArgument = q11EdgeS004G037082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082P03AtanArgument q11EdgeS004G037082P03AtanMagnitude q11EdgeS004G037082P03AtanPositive q11EdgeS004G037082P03AtanValue
    q11EdgeS004G037082P03AtanMagnitude_exact q11EdgeS004G037082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P03AtanArgument = N3.frac (616207383529107916133) (596048616737500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (596048616737500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596048616737499999999 rfl
  have hInt7 : (0 : Int) * 596048616737500000000 ≤ (616207383529107916133 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616207383529107916133 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P03AtanPositive.lo = N3.frac (11825860264653867947209837180946534578399694766465821985006944388667629316725890150189205662198846168047763837772860402203890887489629954862365673919658185417496778797197310859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ced2faf450a64d3
  have hBridge10 : q11EdgeS004G037082P03AtanPositive.hi = N3.frac (11825860264671821609362169531529313837566097751467681166596590488754308925616899268160077352701723644611791268720487180009997819515775761189123320387597085111209222274171782261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fcb4babf7b4c1cb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (881836653605 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (11825860264653867947209837180946534578399694766465821985006944388667629316725890150189205662198846168047763837772860402203890887489629954862365673919658185417496778797197310859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11584274696635857233554626891267638511552069226617661927044480561651195824639387613170886920194574982603236418208955298822912748982060791770541816206697246543018649228970819584 rfl
  have hInt13 : (11825860264653867947209837180946534578399694766465821985006944388667629316725890150189205662198846168047763837772860402203890887489629954862365673919658185417496778797197310859 : Int) * 1099511627776 < ((881836653605 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3160713296632313819919786098092281869607794869783323417183005405937838861265468919300803210687460293282932650443639041038106383128879961238176536319646945456981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G037082P03AtanPositive.lo) = N3.frac (881836653605) 1099511627776 := root129_rdn_cert (881836653605 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((881836653608 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (11825860264671821609362169531529313837566097751467681166596590488754308925616899268160077352701723644611791268720487180009997819515775761189123320387597085111209222274171782261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1834559007750821590821726392690912639411844169778646012664820093213603924240821126683200927231596518371454950622269564685835790609518497971341709098165422377612876039151681535 rfl
  have hInt17 : (11825860264671821609362169531529313837566097751467681166596590488754308925616899268160077352701723644611791268720487180009997819515775761189123320387597085111209222274171782261 : Int) * 1099511627776 ≤ (881836653608 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12910428985517349462652686596669007741748019926622339331562665874375430761664035405788489203650438757514714118030324775175183341501422255037376643428178769622387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G037082P03AtanPositive.hi) = N3.frac (881836653608) 1099511627776 := root129_rup_cert (881836653608 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082P03AtanValue.lo = N3.frac (881836653605) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G037082P03AtanValue.hi = N3.frac (110229581701) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (881836653605 : Int) * 1099511627776 = (881836653605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082P03AtanPositive.lo) = q11EdgeS004G037082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (881836653608 : Int) * 137438953472 = (110229581701 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082P03AtanPositive.hi) = q11EdgeS004G037082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082P03 : EV := ⟨⟨((24538954887 : Rat) / 137438953472), ((196311639101 : Rat) / 1099511627776)⟩, ⟨((431064638107 : Rat) / 1099511627776), ((107766159527 : Rat) / 274877906944)⟩, ⟨((881836653605 : Rat) / 1099511627776), ((110229581701 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G037082P03AtU_exact : edge q11EdgeS004G037082P03U q11EdgeS004G037082Y = q11EdgeS004G037082P03 := by
  refine q11Edge082_exact q11EdgeS004G037082P03U q11EdgeS004G037082Y q11EdgeS004G037082P03LogArgument q11EdgeS004G037082P03AtanArgument q11EdgeS004G037082P03LogValue q11EdgeS004G037082P03AtanValue q11EdgeS004G037082P03
    q11EdgeS004G037082P03LogArgument_exact q11EdgeS004G037082P03AtanArgument_exact q11EdgeS004G037082P03LogValue_exact q11EdgeS004G037082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P03U = N3.frac (1848622150587323748399) (1737781023494164411250) := rfl
  have hBridge5 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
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
  have hInt17 : 0 < (1737781023494164411250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1737781023494164411249 rfl
  have hInt18 : (0 : Int) * 1737781023494164411250 ≤ (1848622150587323748399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848622150587323748399 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082P03LogValue.lo = N3.frac (431064638107) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G037082P03LogValue.hi = N3.frac (107766159527) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (431064638107 : Int) * (1099511627776 : Int) = (431064638107 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.lo) = N3.frac (431064638107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (107766159527 : Int) * (274877906944 : Int) = (107766159527 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.hi) = N3.frac (107766159527) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082P03AtanValue.lo = N3.frac (881836653605) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G037082P03AtanValue.hi = N3.frac (110229581701) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((431064638107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-668446989669 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.lo) - (1 : Rat)) = N3.frac (-668446989669) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1737781023494164411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1910710441860312011050456186880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1848622150587323748399 : Int) * (-668446989669 : Int) * (1910710441860312011050456186880000 : Int) = (-1235705911595529359928424708289931 : Int) * 1737781023494164411250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1235705911595529359928424708289931) (1910710441860312011050456186880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (881836653605 : Int) * (11941940261626950069065351168 : Int) = (9855328454431616113381640625 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082P03AtanValue.lo) = N3.frac (9855328454431616113381640625) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1910710441860312011050456186880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1910710441860312011050456186880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1235705911595529359928424708289931 : Int) * 11941940261626950069065351168 + (9855328454431616113381640625 : Int) * 1910710441860312011050456186880000) * (1910710441860312011050456186880000 : Int) = (341146641113529218212637791710069 : Int) * 1910710441860312011050456186880000 * 11941940261626950069065351168 := rfl
  have hBridge57 : ((q11EdgeS004G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P03AtanValue.lo)) = N3.frac (341146641113529218212637791710069) (1910710441860312011050456186880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((107766159527 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-167111747417 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.hi) - (1 : Rat)) = N3.frac (-167111747417) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1737781023494164411250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (477677610465078002762614046720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1848622150587323748399 : Int) * (-167111747417 : Int) * (477677610465078002762614046720000 : Int) = (-308926477898420184444459346135383 : Int) * 1737781023494164411250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.hi) - (1 : Rat))) = N3.frac (-308926477898420184444459346135383) (477677610465078002762614046720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1492742532703368758633168896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (110229581701 : Int) * (1492742532703368758633168896 : Int) = (1231916056808142981009140625 : Int) * 1390224818795331529 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082P03AtanValue.hi) = N3.frac (1231916056808142981009140625) (1492742532703368758633168896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (477677610465078002762614046720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1492742532703368758633168896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (477677610465078002762614046720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-308926477898420184444459346135383 : Int) * 1492742532703368758633168896 + (1231916056808142981009140625 : Int) * 477677610465078002762614046720000) * (477677610465078002762614046720000 : Int) = (85286660280185569478465653864617 : Int) * 477677610465078002762614046720000 * 1492742532703368758633168896 := rfl
  have hBridge77 : ((q11EdgeS004G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P03AtanValue.hi)) = N3.frac (85286660280185569478465653864617) (477677610465078002762614046720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1910710441860312011050456186880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (196311639096 : Int) * 1910710441860312011050456186880000 ≤ (341146641113529218212637791710069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1611133573822964852885114578796544 rfl
  have hInt80 : (341146641113529218212637791710069 : Int) * 1099511627776 < ((196311639096 : Int)+1) * 1910710441860312011050456186880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299576868037347158165341608083455 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P03AtanValue.lo))) = N3.frac (196311639096) 1099511627776 := root129_rdn_cert (196311639096 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (477677610465078002762614046720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((196311639101 : Int)-1) * 477677610465078002762614046720000 < (85286660280185569478465653864617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474783704930222747306044048801791 rfl
  have hInt84 : (85286660280185569478465653864617 : Int) * 1099511627776 ≤ (196311639101 : Int) * 477677610465078002762614046720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2893905534855255456569997918208 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P03AtanValue.hi))) = N3.frac (196311639101) 1099511627776 := root129_rup_cert (196311639101 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082P03.g.lo = N3.frac (24538954887) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (196311639096 : Int) * 137438953472 = (24538954887 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P03AtanValue.lo))) = q11EdgeS004G037082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082P03.g.hi = N3.frac (196311639101) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (196311639101 : Int) * 1099511627776 = (196311639101 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P03AtanValue.hi))) = q11EdgeS004G037082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082P03.l.lo = N3.frac (431064638107) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (431064638107 : Int) * 1099511627776 = (431064638107 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.lo) = q11EdgeS004G037082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082P03.l.hi = N3.frac (107766159527) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (107766159527 : Int) * 274877906944 = (107766159527 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P03LogValue.hi) = q11EdgeS004G037082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082P03.a.lo = N3.frac (881836653605) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (881836653605 : Int) * 1099511627776 = (881836653605 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G037082P03AtanValue.lo = q11EdgeS004G037082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082P03.a.hi = N3.frac (110229581701) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (110229581701 : Int) * 137438953472 = (110229581701 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G037082P03AtanValue.hi = q11EdgeS004G037082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082P03_exact : edge (q11EdgeS004G037082X - pinnedEdge 3) q11EdgeS004G037082Y = q11EdgeS004G037082P03 := by
  rw [q11EdgeS004G037082P03U_exact]
  exact q11EdgeS004G037082P03AtU_exact

end Li2Lean.P0.Q11Data
end
