/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G006.Coordinates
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
def q11EdgeS000G006082P03U : Rat := ((2226725915504167201671 : Rat) / 1250031068751074301250)
def q11EdgeS000G006082P03LogArgument : Rat := ((4958511962324757501143284825170766785192241 : Rat) / 1562577672842953046441895075998175751562500)
def q11EdgeS000G006082P03AtanArgument : Rat := ((2226725915504167201671 : Rat) / 14270933637500000000)
theorem q11EdgeS000G006082P03U_exact : q11EdgeS000G006082X - pinnedEdge 3 = q11EdgeS000G006082P03U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250031068751074301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 32 - (20 : Int) * 5000124275004297205000) * (1250031068751074301250 : Int) = (2226725915504167201671 : Int) * 5000124275004297205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G006082X - pinnedEdge 3) = N3.frac (2226725915504167201671) (1250031068751074301250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082P03U = N3.frac (2226725915504167201671) (1250031068751074301250) := rfl
  have hInt9 : (1250031068751074301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250031068751074301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226725915504167201671 : Int) * 1250031068751074301250 = (2226725915504167201671 : Int) * 1250031068751074301250 := rfl
  have hBridge12 : (q11EdgeS000G006082X - pinnedEdge 3) = q11EdgeS000G006082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082P03LogArgument_exact : q11EdgeS000G006082P03U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082P03LogArgument := by
  have hBridge1 : q11EdgeS000G006082P03U = N3.frac (2226725915504167201671) (1250031068751074301250) := rfl
  have hInt2 : (1250031068751074301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250031068751074301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562577672842953046441895075998175751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226725915504167201671 : Int) * (2226725915504167201671 : Int) * (1562577672842953046441895075998175751562500 : Int) = (4958308302777871572161878575170766785192241 : Int) * 1250031068751074301250 * 1250031068751074301250 := rfl
  have hBridge6 : (q11EdgeS000G006082P03U * q11EdgeS000G006082P03U) = N3.frac (4958308302777871572161878575170766785192241) (1562577672842953046441895075998175751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03U ^ 2) = (q11EdgeS000G006082P03U * q11EdgeS000G006082P03U) := pow_two q11EdgeS000G006082P03U
  have hBridge8 : (q11EdgeS000G006082P03U ^ 2) = N3.frac (4958308302777871572161878575170766785192241) (1562577672842953046441895075998175751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt10 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11416746910000000 : Int) * (11416746910000000 : Int) * (1000049710619489949722812848638832481 : Int) = (130342110006994548100000000000000 : Int) * 1000024855000859441 * 1000024855000859441 := rfl
  have hBridge14 : (q11EdgeS000G006082Y * q11EdgeS000G006082Y) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G006082Y ^ 2) = (q11EdgeS000G006082Y * q11EdgeS000G006082Y) := pow_two q11EdgeS000G006082Y
  have hBridge16 : (q11EdgeS000G006082Y ^ 2) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := hBridge15.trans hBridge14
  have hInt17 : (1562577672842953046441895075998175751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562577672842953046441895075998175751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4958308302777871572161878575170766785192241 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 1562577672842953046441895075998175751562500) * (1562577672842953046441895075998175751562500 : Int) = (4958511962324757501143284825170766785192241 : Int) * 1562577672842953046441895075998175751562500 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082P03U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (4958511962324757501143284825170766785192241) (1562577672842953046441895075998175751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082P03LogArgument = N3.frac (4958511962324757501143284825170766785192241) (1562577672842953046441895075998175751562500) := rfl
  have hInt23 : (1562577672842953046441895075998175751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562577672842953046441895075998175751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4958511962324757501143284825170766785192241 : Int) * 1562577672842953046441895075998175751562500 = (4958511962324757501143284825170766785192241 : Int) * 1562577672842953046441895075998175751562500 := rfl
  have hBridge26 : ((q11EdgeS000G006082P03U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082P03AtanArgument_exact : q11EdgeS000G006082P03U / q11EdgeS000G006082Y = q11EdgeS000G006082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G006082P03U = N3.frac (2226725915504167201671) (1250031068751074301250) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (1250031068751074301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14270933637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226725915504167201671 : Int) * 1000024855000859441 * (14270933637500000000 : Int) = (2226725915504167201671 : Int) * 1250031068751074301250 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082P03U / q11EdgeS000G006082Y) = N3.frac (2226725915504167201671) (14270933637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082P03AtanArgument = N3.frac (2226725915504167201671) (14270933637500000000) := rfl
  have hInt10 : (14270933637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14270933637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2226725915504167201671 : Int) * 14270933637500000000 = (2226725915504167201671 : Int) * 14270933637500000000 := rfl
  have hBridge13 : (q11EdgeS000G006082P03U / q11EdgeS000G006082Y) = q11EdgeS000G006082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082P03LogK : Int := 2
def q11EdgeS000G006082P03LogDown : Rat := ((872267288499 : Rat) / 1099511627776)
def q11EdgeS000G006082P03LogUp : Rat := ((218066822125 : Rat) / 274877906944)
def q11EdgeS000G006082P03LogY : Rat := ((-227244339277 : Rat) / 1971778916275)
theorem q11EdgeS000G006082P03LogK_exact : logRed q11EdgeS000G006082P03LogArgument = q11EdgeS000G006082P03LogK := by
  have hBridge1 : q11EdgeS000G006082P03LogArgument = N3.frac (4958511962324757501143284825170766785192241) (1562577672842953046441895075998175751562500) := rfl
  have hInt2 : (1562577672842953046441895075998175751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-223279004679885772493092357199382672351139 : Int) * 4958511962324757501143284825170766785192241 + (708529012594211973137326187610516589468685 : Int) * 1562577672842953046441895075998175751562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082P03LogArgument.num = (4958511962324757501143284825170766785192241 : Int) ∧ q11EdgeS000G006082P03LogArgument.den = (1562577672842953046441895075998175751562500 : Nat) := N3.canonical hInt2 (-223279004679885772493092357199382672351139) (708529012594211973137326187610516589468685) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4958511962324757501143284825170766785192241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4958511962324757501143284825170766785192241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4958511962324757501143284825170766785192241 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562577672842953046441895075998175751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562577672842953046441895075998175751562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562577672842953046441895075998175751562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562577672842953046441895075998175751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125155345685906092883790151996351503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4958511962324757501143284825170766785192241 : Int) * 1 * (3125155345685906092883790151996351503125000 : Int) = (4958511962324757501143284825170766785192241 : Int) * 1562577672842953046441895075998175751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082P03LogArgument / pow2z (1 : Int)) = N3.frac (4958511962324757501143284825170766785192241) (3125155345685906092883790151996351503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3125155345685906092883790151996351503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125155345685906092883790151996351503124999 rfl
  have hInt41 : (4 : Int) * 3125155345685906092883790151996351503125000 < (4958511962324757501143284825170766785192241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2374914504230648131894693867526894343076722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G006082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G006082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4958511962324757501143284825170766785192241 : Int) - (Nat.log2 1562577672842953046441895075998175751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G006082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G006082P03LogDown_exact : rdn (q11EdgeS000G006082P03LogArgument / pow2z q11EdgeS000G006082P03LogK) = q11EdgeS000G006082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G006082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P03LogArgument = N3.frac (4958511962324757501143284825170766785192241) (1562577672842953046441895075998175751562500) := rfl
  have hInt10 : (1562577672842953046441895075998175751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958511962324757501143284825170766785192241 : Int) * 1 * (6250310691371812185767580303992703006250000 : Int) = (4958511962324757501143284825170766785192241 : Int) * 1562577672842953046441895075998175751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P03LogArgument / pow2z q11EdgeS000G006082P03LogK) = N3.frac (4958511962324757501143284825170766785192241) (6250310691371812185767580303992703006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250310691371812185767580303992703006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872267288499 : Int) * 6250310691371812185767580303992703006250000 ≤ (4958511962324757501143284825170766785192241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3261455307145528351156170413302084876536016 rfl
  have hInt18 : (4958511962324757501143284825170766785192241 : Int) * 1099511627776 < ((872267288499 : Int)+1) * 6250310691371812185767580303992703006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2988855384226283834611409890690618129713983 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082P03LogArgument / pow2z q11EdgeS000G006082P03LogK)) = N3.frac (872267288499) 1099511627776 := root129_rdn_cert (872267288499 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P03LogDown = N3.frac (872267288499) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872267288499 : Int) * 1099511627776 = (872267288499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082P03LogArgument / pow2z q11EdgeS000G006082P03LogK)) = q11EdgeS000G006082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P03LogUp_exact : rup (q11EdgeS000G006082P03LogArgument / pow2z q11EdgeS000G006082P03LogK) = q11EdgeS000G006082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G006082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P03LogArgument = N3.frac (4958511962324757501143284825170766785192241) (1562577672842953046441895075998175751562500) := rfl
  have hInt10 : (1562577672842953046441895075998175751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958511962324757501143284825170766785192241 : Int) * 1 * (6250310691371812185767580303992703006250000 : Int) = (4958511962324757501143284825170766785192241 : Int) * 1562577672842953046441895075998175751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P03LogArgument / pow2z q11EdgeS000G006082P03LogK) = N3.frac (4958511962324757501143284825170766785192241) (6250310691371812185767580303992703006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250310691371812185767580303992703006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872267288500 : Int)-1) * 6250310691371812185767580303992703006250000 < (4958511962324757501143284825170766785192241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3261455307145528351156170413302084876536015 rfl
  have hInt18 : (4958511962324757501143284825170766785192241 : Int) * 1099511627776 ≤ (872267288500 : Int) * 6250310691371812185767580303992703006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2988855384226283834611409890690618129713984 rfl
  have hBridge19 : (rup (q11EdgeS000G006082P03LogArgument / pow2z q11EdgeS000G006082P03LogK)) = N3.frac (872267288500) 1099511627776 := root129_rup_cert (872267288500 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P03LogUp = N3.frac (218066822125) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872267288500 : Int) * 274877906944 = (218066822125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082P03LogArgument / pow2z q11EdgeS000G006082P03LogK)) = q11EdgeS000G006082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P03LogY_exact : logCoordinate q11EdgeS000G006082P03LogDown = q11EdgeS000G006082P03LogY := by
  have hBridge1 : q11EdgeS000G006082P03LogDown = N3.frac (872267288499) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872267288499 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227244339277 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082P03LogDown - (1 : Rat)) = N3.frac (-227244339277) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872267288499 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971778916275 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082P03LogDown + (1 : Rat)) = N3.frac (1971778916275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227244339277 : Int) * 1099511627776 * (1971778916275 : Int) = (-227244339277 : Int) * 1099511627776 * (1971778916275 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082P03LogDown - (1 : Rat)) / (q11EdgeS000G006082P03LogDown + (1 : Rat))) = N3.frac (-227244339277) (1971778916275) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082P03LogDown = ((q11EdgeS000G006082P03LogDown - (1 : Rat)) / (q11EdgeS000G006082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082P03LogDown = N3.frac (-227244339277) (1971778916275) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt23 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227244339277 : Int) * 1971778916275 = (-227244339277 : Int) * 1971778916275 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082P03LogDown = q11EdgeS000G006082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082P03LogH0 : Rat := ((88338766643177923703305631466658970328172316674549485568088072021598118003953773587404126798247359059240411756193886702923716 : Rat) / 87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875)
def q11EdgeS000G006082P03LogH1 : Rat := ((7600810658279634740899396178458252520604905960599379853401551177137953474835093902317871839271871329 : Rat) / 22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875)
def q11EdgeS000G006082P03LogH2 : Rat := ((1174783864283864083395656239757401163209507803768151186387837613727149727776 : Rat) / 5818144532073507479718266131795505456996597118130071101691321096850341796875)
def q11EdgeS000G006082P03LogH3 : Rat := ((216013944362560932382931977209340544430305019476969 : Rat) / 1496470185129638456277370959298980298682206444921875)
def q11EdgeS000G006082P03LogH4 : Rat := ((43231792948933710622576436 : Rat) / 384903297371994732527686875)
def q11EdgeS000G006082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P03LogP1 : Rat := ((51639989733440284882729 : Rat) / 3887912094666613459875625)
def q11EdgeS000G006082P03LogP2 : Rat := ((2666688539669818024936635188820673689282487441 : Rat) / 15115860455854933901791625851504851501840469140625)
def q11EdgeS000G006082P03LogP3 : Rat := ((137707768810832268668669473219756102514456648677037959020114100306489 : Rat) / 58769136687611186663820870018136418757541385031616879815063849463134765625)
def q11EdgeS000G006082P03LogP4 : Rat := ((7111227767606346622076938705034397746583659343397387884239890891097876557683078852322728481 : Rat) / 228489237320878930141192693694268427470981064721401686093680351594533585809833811032592926025390625)
def q11EdgeS000G006082P03LogP5 : Rat := ((367223728911347215633412114651583885285579895252376359995561962190392052325146358092035534537829257991518393304649 : Rat) / 888346069280995352240538086369118190780734732902299457477325700026577121161786715037058769335288424953849697208404541015625)
def q11EdgeS000G006082P03LogP6 : Rat := ((18963429590857628538926577288038168236689096077410998406878684282596397658798806606323567168654983088301907015401751063041500883735507121 : Rat) / 3453811427007127161144094004696271211133197660069836387799557120810704772206510182794804779935814760123487962255153642581579316544592380523681640625)
theorem q11EdgeS000G006082P03LogH6_exact : hsum (q11EdgeS000G006082P03LogY ^ 2) 6 0 = q11EdgeS000G006082P03LogH6 := by
  have hBridge1 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt2 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge6 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge8 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082P03LogH5_exact : hsum (q11EdgeS000G006082P03LogY ^ 2) 5 1 = q11EdgeS000G006082P03LogH5 := by
  have hBridge1 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt2 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge6 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge8 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51639989733440284882729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887912094666613459875625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH6)) = q11EdgeS000G006082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P03LogY ^ 2) 5 0 q11EdgeS000G006082P03LogH6 q11EdgeS000G006082P03LogH5 q11EdgeS000G006082P03LogH6_exact hBridge32
theorem q11EdgeS000G006082P03LogH4_exact : hsum (q11EdgeS000G006082P03LogY ^ 2) 4 2 = q11EdgeS000G006082P03LogH4 := by
  have hBridge1 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt2 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge6 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge8 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P03LogH4 = N3.frac (43231792948933710622576436) (384903297371994732527686875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42767033041332748058631875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51639989733440284882729 : Int) * (1 : Int) * (42767033041332748058631875 : Int) = (51639989733440284882729 : Int) * 3887912094666613459875625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH5) = N3.frac (51639989733440284882729) (42767033041332748058631875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42767033041332748058631875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384903297371994732527686875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42767033041332748058631875 + (51639989733440284882729 : Int) * 9) * (384903297371994732527686875 : Int) = (43231792948933710622576436 : Int) * 9 * 42767033041332748058631875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH5)) = N3.frac (43231792948933710622576436) (384903297371994732527686875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384903297371994732527686875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384903297371994732527686875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43231792948933710622576436 : Int) * 384903297371994732527686875 = (43231792948933710622576436 : Int) * 384903297371994732527686875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH5)) = q11EdgeS000G006082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P03LogY ^ 2) 4 1 q11EdgeS000G006082P03LogH5 q11EdgeS000G006082P03LogH4 q11EdgeS000G006082P03LogH5_exact hBridge32
theorem q11EdgeS000G006082P03LogH3_exact : hsum (q11EdgeS000G006082P03LogY ^ 2) 3 3 = q11EdgeS000G006082P03LogH3 := by
  have hBridge1 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt2 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge6 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge8 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P03LogH3 = N3.frac (216013944362560932382931977209340544430305019476969) (1496470185129638456277370959298980298682206444921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P03LogH4 = N3.frac (43231792948933710622576436) (384903297371994732527686875) := rfl
  have hInt19 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384903297371994732527686875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1496470185129638456277370959298980298682206444921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51639989733440284882729 : Int) * (43231792948933710622576436 : Int) * (1496470185129638456277370959298980298682206444921875 : Int) = (2232489344041152914736125880914787475704098773844 : Int) * 3887912094666613459875625 * 384903297371994732527686875 := rfl
  have hBridge23 : ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH4) = N3.frac (2232489344041152914736125880914787475704098773844) (1496470185129638456277370959298980298682206444921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1496470185129638456277370959298980298682206444921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1496470185129638456277370959298980298682206444921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1496470185129638456277370959298980298682206444921875 + (2232489344041152914736125880914787475704098773844 : Int) * 7) * (1496470185129638456277370959298980298682206444921875 : Int) = (216013944362560932382931977209340544430305019476969 : Int) * 7 * 1496470185129638456277370959298980298682206444921875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH4)) = N3.frac (216013944362560932382931977209340544430305019476969) (1496470185129638456277370959298980298682206444921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1496470185129638456277370959298980298682206444921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1496470185129638456277370959298980298682206444921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216013944362560932382931977209340544430305019476969 : Int) * 1496470185129638456277370959298980298682206444921875 = (216013944362560932382931977209340544430305019476969 : Int) * 1496470185129638456277370959298980298682206444921875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH4)) = q11EdgeS000G006082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P03LogY ^ 2) 3 2 q11EdgeS000G006082P03LogH4 q11EdgeS000G006082P03LogH3 q11EdgeS000G006082P03LogH4_exact hBridge32
theorem q11EdgeS000G006082P03LogH2_exact : hsum (q11EdgeS000G006082P03LogY ^ 2) 2 4 = q11EdgeS000G006082P03LogH2 := by
  have hBridge1 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt2 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge6 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge8 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P03LogH2 = N3.frac (1174783864283864083395656239757401163209507803768151186387837613727149727776) (5818144532073507479718266131795505456996597118130071101691321096850341796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P03LogH3 = N3.frac (216013944362560932382931977209340544430305019476969) (1496470185129638456277370959298980298682206444921875) := rfl
  have hInt19 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1496470185129638456277370959298980298682206444921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5818144532073507479718266131795505456996597118130071101691321096850341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51639989733440284882729 : Int) * (216013944362560932382931977209340544430305019476969 : Int) * (5818144532073507479718266131795505456996597118130071101691321096850341796875 : Int) = (11154957869162587452003013398300071810188380142136966049573394357081368401 : Int) * 3887912094666613459875625 * 1496470185129638456277370959298980298682206444921875 := rfl
  have hBridge23 : ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH3) = N3.frac (11154957869162587452003013398300071810188380142136966049573394357081368401) (5818144532073507479718266131795505456996597118130071101691321096850341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5818144532073507479718266131795505456996597118130071101691321096850341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5818144532073507479718266131795505456996597118130071101691321096850341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5818144532073507479718266131795505456996597118130071101691321096850341796875 + (11154957869162587452003013398300071810188380142136966049573394357081368401 : Int) * 5) * (5818144532073507479718266131795505456996597118130071101691321096850341796875 : Int) = (1174783864283864083395656239757401163209507803768151186387837613727149727776 : Int) * 5 * 5818144532073507479718266131795505456996597118130071101691321096850341796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH3)) = N3.frac (1174783864283864083395656239757401163209507803768151186387837613727149727776) (5818144532073507479718266131795505456996597118130071101691321096850341796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5818144532073507479718266131795505456996597118130071101691321096850341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5818144532073507479718266131795505456996597118130071101691321096850341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1174783864283864083395656239757401163209507803768151186387837613727149727776 : Int) * 5818144532073507479718266131795505456996597118130071101691321096850341796875 = (1174783864283864083395656239757401163209507803768151186387837613727149727776 : Int) * 5818144532073507479718266131795505456996597118130071101691321096850341796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH3)) = q11EdgeS000G006082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P03LogY ^ 2) 2 3 q11EdgeS000G006082P03LogH3 q11EdgeS000G006082P03LogH2 q11EdgeS000G006082P03LogH3_exact hBridge32
theorem q11EdgeS000G006082P03LogH1_exact : hsum (q11EdgeS000G006082P03LogY ^ 2) 1 5 = q11EdgeS000G006082P03LogH1 := by
  have hBridge1 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt2 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge6 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge8 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P03LogH1 = N3.frac (7600810658279634740899396178458252520604905960599379853401551177137953474835093902317871839271871329) (22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P03LogH2 = N3.frac (1174783864283864083395656239757401163209507803768151186387837613727149727776) (5818144532073507479718266131795505456996597118130071101691321096850341796875) := rfl
  have hInt19 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5818144532073507479718266131795505456996597118130071101691321096850341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51639989733440284882729 : Int) * (1174783864283864083395656239757401163209507803768151186387837613727149727776 : Int) * (22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 : Int) = (60665826690630046240037286547394414062530824793124212310099574518345143110578138242305280433980704 : Int) * 3887912094666613459875625 * 5818144532073507479718266131795505456996597118130071101691321096850341796875 := rfl
  have hBridge23 : ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH2) = N3.frac (60665826690630046240037286547394414062530824793124212310099574518345143110578138242305280433980704) (22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 + (60665826690630046240037286547394414062530824793124212310099574518345143110578138242305280433980704 : Int) * 3) * (22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 : Int) = (7600810658279634740899396178458252520604905960599379853401551177137953474835093902317871839271871329 : Int) * 3 * 22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH2)) = N3.frac (7600810658279634740899396178458252520604905960599379853401551177137953474835093902317871839271871329) (22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7600810658279634740899396178458252520604905960599379853401551177137953474835093902317871839271871329 : Int) * 22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 = (7600810658279634740899396178458252520604905960599379853401551177137953474835093902317871839271871329 : Int) * 22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH2)) = q11EdgeS000G006082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P03LogY ^ 2) 1 4 q11EdgeS000G006082P03LogH2 q11EdgeS000G006082P03LogH1 q11EdgeS000G006082P03LogH2_exact hBridge32
theorem q11EdgeS000G006082P03LogH0_exact : hsum (q11EdgeS000G006082P03LogY ^ 2) 0 6 = q11EdgeS000G006082P03LogH0 := by
  have hBridge1 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt2 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge6 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge8 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P03LogH0 = N3.frac (88338766643177923703305631466658970328172316674549485568088072021598118003953773587404126798247359059240411756193886702923716) (87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P03LogH1 = N3.frac (7600810658279634740899396178458252520604905960599379853401551177137953474835093902317871839271871329) (22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875) := rfl
  have hInt19 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51639989733440284882729 : Int) * (7600810658279634740899396178458252520604905960599379853401551177137953474835093902317871839271871329 : Int) * (87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 : Int) = (392505784359383831492360916116269440879578117221839277832827718966983008936888798735308634053804988809291732561837142376841 : Int) * 3887912094666613459875625 * 22620434494767014083978076675732574319627125407418766923274354807858824995173547292226699676513671875 := rfl
  have hBridge23 : ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH1) = N3.frac (392505784359383831492360916116269440879578117221839277832827718966983008936888798735308634053804988809291732561837142376841) (87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 + (392505784359383831492360916116269440879578117221839277832827718966983008936888798735308634053804988809291732561837142376841 : Int) * 1) * (87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 : Int) = (88338766643177923703305631466658970328172316674549485568088072021598118003953773587404126798247359059240411756193886702923716 : Int) * 1 * 87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH1)) = N3.frac (88338766643177923703305631466658970328172316674549485568088072021598118003953773587404126798247359059240411756193886702923716) (87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88338766643177923703305631466658970328172316674549485568088072021598118003953773587404126798247359059240411756193886702923716 : Int) * 87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 = (88338766643177923703305631466658970328172316674549485568088072021598118003953773587404126798247359059240411756193886702923716 : Int) * 87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P03LogY ^ 2) * q11EdgeS000G006082P03LogH1)) = q11EdgeS000G006082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P03LogY ^ 2) 0 5 q11EdgeS000G006082P03LogH1 q11EdgeS000G006082P03LogH0 q11EdgeS000G006082P03LogH1_exact hBridge32
theorem q11EdgeS000G006082P03LogP0_exact : (q11EdgeS000G006082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P03LogP0 := by
  have hBridge1 : q11EdgeS000G006082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082P03LogP1_exact : (q11EdgeS000G006082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P03LogP1 := by
  have hBridge1 : q11EdgeS000G006082P03LogP1 = N3.frac (51639989733440284882729) (3887912094666613459875625) := rfl
  have hBridge2 : q11EdgeS000G006082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt4 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge8 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge10 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51639989733440284882729 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1 * 3887912094666613459875625 := rfl
  have hBridge15 : (q11EdgeS000G006082P03LogP0 * (q11EdgeS000G006082P03LogY ^ 2)) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51639989733440284882729 : Int) * 3887912094666613459875625 = (51639989733440284882729 : Int) * 3887912094666613459875625 := rfl
  have hBridge19 : (q11EdgeS000G006082P03LogP0 * (q11EdgeS000G006082P03LogY ^ 2)) = q11EdgeS000G006082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P03LogY ^ 2) 0 q11EdgeS000G006082P03LogP0 q11EdgeS000G006082P03LogP1 q11EdgeS000G006082P03LogP0_exact hBridge19
theorem q11EdgeS000G006082P03LogP2_exact : (q11EdgeS000G006082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P03LogP2 := by
  have hBridge1 : q11EdgeS000G006082P03LogP2 = N3.frac (2666688539669818024936635188820673689282487441) (15115860455854933901791625851504851501840469140625) := rfl
  have hBridge2 : q11EdgeS000G006082P03LogP1 = N3.frac (51639989733440284882729) (3887912094666613459875625) := rfl
  have hBridge3 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt4 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge8 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge10 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge9.trans hBridge8
  have hInt11 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15115860455854933901791625851504851501840469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51639989733440284882729 : Int) * (51639989733440284882729 : Int) * (15115860455854933901791625851504851501840469140625 : Int) = (2666688539669818024936635188820673689282487441 : Int) * 3887912094666613459875625 * 3887912094666613459875625 := rfl
  have hBridge15 : (q11EdgeS000G006082P03LogP1 * (q11EdgeS000G006082P03LogY ^ 2)) = N3.frac (2666688539669818024936635188820673689282487441) (15115860455854933901791625851504851501840469140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15115860455854933901791625851504851501840469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15115860455854933901791625851504851501840469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2666688539669818024936635188820673689282487441 : Int) * 15115860455854933901791625851504851501840469140625 = (2666688539669818024936635188820673689282487441 : Int) * 15115860455854933901791625851504851501840469140625 := rfl
  have hBridge19 : (q11EdgeS000G006082P03LogP1 * (q11EdgeS000G006082P03LogY ^ 2)) = q11EdgeS000G006082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P03LogY ^ 2) 1 q11EdgeS000G006082P03LogP1 q11EdgeS000G006082P03LogP2 q11EdgeS000G006082P03LogP1_exact hBridge19
theorem q11EdgeS000G006082P03LogP3_exact : (q11EdgeS000G006082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P03LogP3 := by
  have hBridge1 : q11EdgeS000G006082P03LogP3 = N3.frac (137707768810832268668669473219756102514456648677037959020114100306489) (58769136687611186663820870018136418757541385031616879815063849463134765625) := rfl
  have hBridge2 : q11EdgeS000G006082P03LogP2 = N3.frac (2666688539669818024936635188820673689282487441) (15115860455854933901791625851504851501840469140625) := rfl
  have hBridge3 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt4 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge8 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge10 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge9.trans hBridge8
  have hInt11 : (15115860455854933901791625851504851501840469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58769136687611186663820870018136418757541385031616879815063849463134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2666688539669818024936635188820673689282487441 : Int) * (51639989733440284882729 : Int) * (58769136687611186663820870018136418757541385031616879815063849463134765625 : Int) = (137707768810832268668669473219756102514456648677037959020114100306489 : Int) * 15115860455854933901791625851504851501840469140625 * 3887912094666613459875625 := rfl
  have hBridge15 : (q11EdgeS000G006082P03LogP2 * (q11EdgeS000G006082P03LogY ^ 2)) = N3.frac (137707768810832268668669473219756102514456648677037959020114100306489) (58769136687611186663820870018136418757541385031616879815063849463134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58769136687611186663820870018136418757541385031616879815063849463134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58769136687611186663820870018136418757541385031616879815063849463134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137707768810832268668669473219756102514456648677037959020114100306489 : Int) * 58769136687611186663820870018136418757541385031616879815063849463134765625 = (137707768810832268668669473219756102514456648677037959020114100306489 : Int) * 58769136687611186663820870018136418757541385031616879815063849463134765625 := rfl
  have hBridge19 : (q11EdgeS000G006082P03LogP2 * (q11EdgeS000G006082P03LogY ^ 2)) = q11EdgeS000G006082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P03LogY ^ 2) 2 q11EdgeS000G006082P03LogP2 q11EdgeS000G006082P03LogP3 q11EdgeS000G006082P03LogP2_exact hBridge19
theorem q11EdgeS000G006082P03LogP4_exact : (q11EdgeS000G006082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P03LogP4 := by
  have hBridge1 : q11EdgeS000G006082P03LogP4 = N3.frac (7111227767606346622076938705034397746583659343397387884239890891097876557683078852322728481) (228489237320878930141192693694268427470981064721401686093680351594533585809833811032592926025390625) := rfl
  have hBridge2 : q11EdgeS000G006082P03LogP3 = N3.frac (137707768810832268668669473219756102514456648677037959020114100306489) (58769136687611186663820870018136418757541385031616879815063849463134765625) := rfl
  have hBridge3 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt4 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge8 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge10 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge9.trans hBridge8
  have hInt11 : (58769136687611186663820870018136418757541385031616879815063849463134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228489237320878930141192693694268427470981064721401686093680351594533585809833811032592926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137707768810832268668669473219756102514456648677037959020114100306489 : Int) * (51639989733440284882729 : Int) * (228489237320878930141192693694268427470981064721401686093680351594533585809833811032592926025390625 : Int) = (7111227767606346622076938705034397746583659343397387884239890891097876557683078852322728481 : Int) * 58769136687611186663820870018136418757541385031616879815063849463134765625 * 3887912094666613459875625 := rfl
  have hBridge15 : (q11EdgeS000G006082P03LogP3 * (q11EdgeS000G006082P03LogY ^ 2)) = N3.frac (7111227767606346622076938705034397746583659343397387884239890891097876557683078852322728481) (228489237320878930141192693694268427470981064721401686093680351594533585809833811032592926025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228489237320878930141192693694268427470981064721401686093680351594533585809833811032592926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228489237320878930141192693694268427470981064721401686093680351594533585809833811032592926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7111227767606346622076938705034397746583659343397387884239890891097876557683078852322728481 : Int) * 228489237320878930141192693694268427470981064721401686093680351594533585809833811032592926025390625 = (7111227767606346622076938705034397746583659343397387884239890891097876557683078852322728481 : Int) * 228489237320878930141192693694268427470981064721401686093680351594533585809833811032592926025390625 := rfl
  have hBridge19 : (q11EdgeS000G006082P03LogP3 * (q11EdgeS000G006082P03LogY ^ 2)) = q11EdgeS000G006082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P03LogY ^ 2) 3 q11EdgeS000G006082P03LogP3 q11EdgeS000G006082P03LogP4 q11EdgeS000G006082P03LogP3_exact hBridge19
theorem q11EdgeS000G006082P03LogP5_exact : (q11EdgeS000G006082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P03LogP5 := by
  have hBridge1 : q11EdgeS000G006082P03LogP5 = N3.frac (367223728911347215633412114651583885285579895252376359995561962190392052325146358092035534537829257991518393304649) (888346069280995352240538086369118190780734732902299457477325700026577121161786715037058769335288424953849697208404541015625) := rfl
  have hBridge2 : q11EdgeS000G006082P03LogP4 = N3.frac (7111227767606346622076938705034397746583659343397387884239890891097876557683078852322728481) (228489237320878930141192693694268427470981064721401686093680351594533585809833811032592926025390625) := rfl
  have hBridge3 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt4 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge8 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge10 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge9.trans hBridge8
  have hInt11 : (228489237320878930141192693694268427470981064721401686093680351594533585809833811032592926025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888346069280995352240538086369118190780734732902299457477325700026577121161786715037058769335288424953849697208404541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7111227767606346622076938705034397746583659343397387884239890891097876557683078852322728481 : Int) * (51639989733440284882729 : Int) * (888346069280995352240538086369118190780734732902299457477325700026577121161786715037058769335288424953849697208404541015625 : Int) = (367223728911347215633412114651583885285579895252376359995561962190392052325146358092035534537829257991518393304649 : Int) * 228489237320878930141192693694268427470981064721401686093680351594533585809833811032592926025390625 * 3887912094666613459875625 := rfl
  have hBridge15 : (q11EdgeS000G006082P03LogP4 * (q11EdgeS000G006082P03LogY ^ 2)) = N3.frac (367223728911347215633412114651583885285579895252376359995561962190392052325146358092035534537829257991518393304649) (888346069280995352240538086369118190780734732902299457477325700026577121161786715037058769335288424953849697208404541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888346069280995352240538086369118190780734732902299457477325700026577121161786715037058769335288424953849697208404541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888346069280995352240538086369118190780734732902299457477325700026577121161786715037058769335288424953849697208404541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (367223728911347215633412114651583885285579895252376359995561962190392052325146358092035534537829257991518393304649 : Int) * 888346069280995352240538086369118190780734732902299457477325700026577121161786715037058769335288424953849697208404541015625 = (367223728911347215633412114651583885285579895252376359995561962190392052325146358092035534537829257991518393304649 : Int) * 888346069280995352240538086369118190780734732902299457477325700026577121161786715037058769335288424953849697208404541015625 := rfl
  have hBridge19 : (q11EdgeS000G006082P03LogP4 * (q11EdgeS000G006082P03LogY ^ 2)) = q11EdgeS000G006082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P03LogY ^ 2) 4 q11EdgeS000G006082P03LogP4 q11EdgeS000G006082P03LogP5 q11EdgeS000G006082P03LogP4_exact hBridge19
theorem q11EdgeS000G006082P03LogP6_exact : (q11EdgeS000G006082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P03LogP6 := by
  have hBridge1 : q11EdgeS000G006082P03LogP6 = N3.frac (18963429590857628538926577288038168236689096077410998406878684282596397658798806606323567168654983088301907015401751063041500883735507121) (3453811427007127161144094004696271211133197660069836387799557120810704772206510182794804779935814760123487962255153642581579316544592380523681640625) := rfl
  have hBridge2 : q11EdgeS000G006082P03LogP5 = N3.frac (367223728911347215633412114651583885285579895252376359995561962190392052325146358092035534537829257991518393304649) (888346069280995352240538086369118190780734732902299457477325700026577121161786715037058769335288424953849697208404541015625) := rfl
  have hBridge3 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hInt4 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge8 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge10 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge9.trans hBridge8
  have hInt11 : (888346069280995352240538086369118190780734732902299457477325700026577121161786715037058769335288424953849697208404541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3453811427007127161144094004696271211133197660069836387799557120810704772206510182794804779935814760123487962255153642581579316544592380523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (367223728911347215633412114651583885285579895252376359995561962190392052325146358092035534537829257991518393304649 : Int) * (51639989733440284882729 : Int) * (3453811427007127161144094004696271211133197660069836387799557120810704772206510182794804779935814760123487962255153642581579316544592380523681640625 : Int) = (18963429590857628538926577288038168236689096077410998406878684282596397658798806606323567168654983088301907015401751063041500883735507121 : Int) * 888346069280995352240538086369118190780734732902299457477325700026577121161786715037058769335288424953849697208404541015625 * 3887912094666613459875625 := rfl
  have hBridge15 : (q11EdgeS000G006082P03LogP5 * (q11EdgeS000G006082P03LogY ^ 2)) = N3.frac (18963429590857628538926577288038168236689096077410998406878684282596397658798806606323567168654983088301907015401751063041500883735507121) (3453811427007127161144094004696271211133197660069836387799557120810704772206510182794804779935814760123487962255153642581579316544592380523681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3453811427007127161144094004696271211133197660069836387799557120810704772206510182794804779935814760123487962255153642581579316544592380523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3453811427007127161144094004696271211133197660069836387799557120810704772206510182794804779935814760123487962255153642581579316544592380523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18963429590857628538926577288038168236689096077410998406878684282596397658798806606323567168654983088301907015401751063041500883735507121 : Int) * 3453811427007127161144094004696271211133197660069836387799557120810704772206510182794804779935814760123487962255153642581579316544592380523681640625 = (18963429590857628538926577288038168236689096077410998406878684282596397658798806606323567168654983088301907015401751063041500883735507121 : Int) * 3453811427007127161144094004696271211133197660069836387799557120810704772206510182794804779935814760123487962255153642581579316544592380523681640625 := rfl
  have hBridge19 : (q11EdgeS000G006082P03LogP5 * (q11EdgeS000G006082P03LogY ^ 2)) = q11EdgeS000G006082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P03LogY ^ 2) 5 q11EdgeS000G006082P03LogP5 q11EdgeS000G006082P03LogP6 q11EdgeS000G006082P03LogP5_exact hBridge19
def q11EdgeS000G006082P03LogPositive : QI := ⟨((634840903341 : Rat) / 549755813888), ((1269681806687 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082P03LogPositive_exact : logPos q11EdgeS000G006082P03LogArgument q11EdgeS000G006082P03LogK = q11EdgeS000G006082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082P03LogArgument q11EdgeS000G006082P03LogK q11EdgeS000G006082P03LogDown q11EdgeS000G006082P03LogUp q11EdgeS000G006082P03LogY q11EdgeS000G006082P03LogH0 q11EdgeS000G006082P03LogP6 q11EdgeS000G006082P03LogPositive
    q11EdgeS000G006082P03LogDown_exact q11EdgeS000G006082P03LogUp_exact q11EdgeS000G006082P03LogY_exact q11EdgeS000G006082P03LogH0_exact q11EdgeS000G006082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P03LogDown = N3.frac (872267288499) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082P03LogUp = N3.frac (218066822125) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G006082P03LogY = N3.frac (-227244339277) (1971778916275) := rfl
  have hBridge7 : q11EdgeS000G006082P03LogH0 = N3.frac (88338766643177923703305631466658970328172316674549485568088072021598118003953773587404126798247359059240411756193886702923716) (87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875) := rfl
  have hBridge8 : q11EdgeS000G006082P03LogP6 = N3.frac (18963429590857628538926577288038168236689096077410998406878684282596397658798806606323567168654983088301907015401751063041500883735507121) (3453811427007127161144094004696271211133197660069836387799557120810704772206510182794804779935814760123487962255153642581579316544592380523681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872267288499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872267288498 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971778916275 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971778916274 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227244339277 : Int) * 1 < (0 : Int) * 1971778916275 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227244339276 rfl
  have hBridge16 : q11EdgeS000G006082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G006082P03LogY) = N3.frac (227244339277) (1971778916275) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227244339277) (1971778916275))
  have hInt18 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227244339277 : Int) * (88338766643177923703305631466658970328172316674549485568088072021598118003953773587404126798247359059240411756193886702923716 : Int) * (173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625 : Int) = (-20074484658374054491510405203434178166910665961710407689560420922692853999435153352520504803850850591027267671033702996112495826553593332 : Int) * 1971778916275 * 87946260858818539871813270550542700887292738557327646290255244302631134995016884788668818164193554070431120023632049560546875 := rfl
  have hBridge22 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogH0) = N3.frac (-20074484658374054491510405203434178166910665961710407689560420922692853999435153352520504803850850591027267671033702996112495826553593332) (173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20074484658374054491510405203434178166910665961710407689560420922692853999435153352520504803850850591027267671033702996112495826553593332 : Int) * (173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625 : Int) = (-40148969316748108983020810406868356333821331923420815379120841845385707998870306705041009607701701182054535342067405992224991653107186664 : Int) * 1 * 173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogH0)) = N3.frac (-40148969316748108983020810406868356333821331923420815379120841845385707998870306705041009607701701182054535342067405992224991653107186664) (173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3453811427007127161144094004696271211133197660069836387799557120810704772206510182794804779935814760123487962255153642581579316544592380523681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6810152552562324460501818965696738409221698196847867833551971371597090705160323388730892319682030691775440179388474954403125158054251541780607402324676513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227244339277 : Int) * (18963429590857628538926577288038168236689096077410998406878684282596397658798806606323567168654983088301907015401751063041500883735507121 : Int) * (6810152552562324460501818965696738409221698196847867833551971371597090705160323388730892319682030691775440179388474954403125158054251541780607402324676513671875 : Int) = (4309332027800352237103468930635308056503781788181634777744046221693703136034084492730101671314731256674775807614061983029698242354886911336173491517 : Int) * 1971778916275 * 3453811427007127161144094004696271211133197660069836387799557120810704772206510182794804779935814760123487962255153642581579316544592380523681640625 := rfl
  have hBridge32 : ((-q11EdgeS000G006082P03LogY) * q11EdgeS000G006082P03LogP6) = N3.frac (4309332027800352237103468930635308056503781788181634777744046221693703136034084492730101671314731256674775807614061983029698242354886911336173491517) (6810152552562324460501818965696738409221698196847867833551971371597090705160323388730892319682030691775440179388474954403125158054251541780607402324676513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971778916275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227244339277 : Int) * (-227244339277 : Int) * (3887912094666613459875625 : Int) = (51639989733440284882729 : Int) * 1971778916275 * 1971778916275 := rfl
  have hBridge37 : (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) = N3.frac (51639989733440284882729) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G006082P03LogY ^ 2) = (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogY) := pow_two q11EdgeS000G006082P03LogY
  have hBridge39 : (q11EdgeS000G006082P03LogY ^ 2) = N3.frac (51639989733440284882729) (3887912094666613459875625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3887912094666613459875625 - (51639989733440284882729 : Int) * 1) * (3887912094666613459875625 : Int) = (3836272104933173174992896 : Int) * 1 * 3887912094666613459875625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G006082P03LogY ^ 2)) = N3.frac (3836272104933173174992896) (3887912094666613459875625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6810152552562324460501818965696738409221698196847867833551971371597090705160323388730892319682030691775440179388474954403125158054251541780607402324676513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3887912094666613459875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6719698807895641957697799391835655276294622821500879588527294480327005618731060053985266588982220390301802030327567371496137285727409930240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3836272104933173174992896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4309332027800352237103468930635308056503781788181634777744046221693703136034084492730101671314731256674775807614061983029698242354886911336173491517 : Int) * 3887912094666613459875625 * (6719698807895641957697799391835655276294622821500879588527294480327005618731060053985266588982220390301802030327567371496137285727409930240000000000000000000000 : Int) = (4309332027800352237103468930635308056503781788181634777744046221693703136034084492730101671314731256674775807614061983029698242354886911336173491517 : Int) * 6810152552562324460501818965696738409221698196847867833551971371597090705160323388730892319682030691775440179388474954403125158054251541780607402324676513671875 * (3836272104933173174992896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G006082P03LogY) * q11EdgeS000G006082P03LogP6) / ((1 : Rat) - (q11EdgeS000G006082P03LogY ^ 2))) = N3.frac (4309332027800352237103468930635308056503781788181634777744046221693703136034084492730101671314731256674775807614061983029698242354886911336173491517) (6719698807895641957697799391835655276294622821500879588527294480327005618731060053985266588982220390301802030327567371496137285727409930240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6719698807895641957697799391835655276294622821500879588527294480327005618731060053985266588982220390301802030327567371496137285727409930240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3359849403947820978848899695917827638147311410750439794263647240163502809365530026992633294491110195150901015163783685748068642863704965120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4309332027800352237103468930635308056503781788181634777744046221693703136034084492730101671314731256674775807614061983029698242354886911336173491517 : Int) * (3359849403947820978848899695917827638147311410750439794263647240163502809365530026992633294491110195150901015163783685748068642863704965120000000000000000000000 : Int) = (4309332027800352237103468930635308056503781788181634777744046221693703136034084492730101671314731256674775807614061983029698242354886911336173491517 : Int) * 1 * 6719698807895641957697799391835655276294622821500879588527294480327005618731060053985266588982220390301802030327567371496137285727409930240000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G006082P03LogY) * q11EdgeS000G006082P03LogP6) / ((1 : Rat) - (q11EdgeS000G006082P03LogY ^ 2)))) = N3.frac (4309332027800352237103468930635308056503781788181634777744046221693703136034084492730101671314731256674775807614061983029698242354886911336173491517) (3359849403947820978848899695917827638147311410750439794263647240163502809365530026992633294491110195150901015163783685748068642863704965120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G006082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G006082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G006082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G006082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((218066822125 : Int) * 1099511627776 - (872267288499 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G006082P03LogUp - q11EdgeS000G006082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872267288499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872267288499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872267288499 : Int) = (1 : Int) * 1099511627776 * (872267288499 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G006082P03LogUp - q11EdgeS000G006082P03LogDown) / q11EdgeS000G006082P03LogDown) = N3.frac (1) (872267288499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3359849403947820978848899695917827638147311410750439794263647240163502809365530026992633294491110195150901015163783685748068642863704965120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7391668688685206153467579331019220803924085103650967547380023928359706180604166059383793247880442429331982233360324108645751014300150923264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-40148969316748108983020810406868356333821331923420815379120841845385707998870306705041009607701701182054535342067405992224991653107186664 : Int) * 3359849403947820978848899695917827638147311410750439794263647240163502809365530026992633294491110195150901015163783685748068642863704965120000000000000000000000 - (4309332027800352237103468930635308056503781788181634777744046221693703136034084492730101671314731256674775807614061983029698242354886911336173491517 : Int) * 173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625) * (7391668688685206153467579331019220803924085103650967547380023928359706180604166059383793247880442429331982233360324108645751014300150923264000000000000000000000 : Int) = (-1711359678139021104420235662391042493603014271367385627513638063432015967659214890220742339056950141233020508233142930984802194864404436623556159092260301080659 : Int) * 173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625 * 3359849403947820978848899695917827638147311410750439794263647240163502809365530026992633294491110195150901015163783685748068642863704965120000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P03LogY) * q11EdgeS000G006082P03LogP6) / ((1 : Rat) - (q11EdgeS000G006082P03LogY ^ 2))))) = N3.frac (-1711359678139021104420235662391042493603014271367385627513638063432015967659214890220742339056950141233020508233142930984802194864404436623556159092260301080659) (7391668688685206153467579331019220803924085103650967547380023928359706180604166059383793247880442429331982233360324108645751014300150923264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G006082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7391668688685206153467579331019220803924085103650967547380023928359706180604166059383793247880442429331982233360324108645751014300150923264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7391668688685206153467579331019220803924085103650967547380023928359706180604166059383793247880442429331982233360324108645751014300150923264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1711359678139021104420235662391042493603014271367385627513638063432015967659214890220742339056950141233020508233142930984802194864404436623556159092260301080659 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7391668688685206153467579331019220803924085103650967547380023928359706180604166059383793247880442429331982233360324108645751014300150923264000000000000000000000) * (7391668688685206153467579331019220803924085103650967547380023928359706180604166059383793247880442429331982233360324108645751014300150923264000000000000000000000 : Int) = (8535668944251736423556740820081148550442713694038996734247284964496354974269960947553649412127604565933744460524782125148616439558273688535399032821457106073517 : Int) * 7391668688685206153467579331019220803924085103650967547380023928359706180604166059383793247880442429331982233360324108645751014300150923264000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P03LogY) * q11EdgeS000G006082P03LogP6) / ((1 : Rat) - (q11EdgeS000G006082P03LogY ^ 2))))) + ((q11EdgeS000G006082P03LogK : Rat) * L2.lo)) = N3.frac (8535668944251736423556740820081148550442713694038996734247284964496354974269960947553649412127604565933744460524782125148616439558273688535399032821457106073517) (7391668688685206153467579331019220803924085103650967547380023928359706180604166059383793247880442429331982233360324108645751014300150923264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3359849403947820978848899695917827638147311410750439794263647240163502809365530026992633294491110195150901015163783685748068642863704965120000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12319447814475343589112632218365368006540141839418279245633373213932843634340276765639655413134070715553303722267206847742918357166918205440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-40148969316748108983020810406868356333821331923420815379120841845385707998870306705041009607701701182054535342067405992224991653107186664 : Int) * 3359849403947820978848899695917827638147311410750439794263647240163502809365530026992633294491110195150901015163783685748068642863704965120000000000000000000000 + (4309332027800352237103468930635308056503781788181634777744046221693703136034084492730101671314731256674775807614061983029698242354886911336173491517 : Int) * 173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625) * (12319447814475343589112632218365368006540141839418279245633373213932843634340276765639655413134070715553303722267206847742918357166918205440000000000000000000000 : Int) = (-2852266130200100072496523520912978717180364859864614979409398117349903607139604327370320612148229489798726151172956529052167203565122940595324427803968562863307 : Int) * 173410582926639671325321848025312459368657556951244413362296009704177387491547620613927934679678601054335288862231655071852207183837890625 * 3359849403947820978848899695917827638147311410750439794263647240163502809365530026992633294491110195150901015163783685748068642863704965120000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P03LogY) * q11EdgeS000G006082P03LogP6) / ((1 : Rat) - (q11EdgeS000G006082P03LogY ^ 2))))) = N3.frac (-2852266130200100072496523520912978717180364859864614979409398117349903607139604327370320612148229489798726151172956529052167203565122940595324427803968562863307) (12319447814475343589112632218365368006540141839418279245633373213932843634340276765639655413134070715553303722267206847742918357166918205440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12319447814475343589112632218365368006540141839418279245633373213932843634340276765639655413134070715553303722267206847742918357166918205440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872267288499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36958343443426030767337896655096104019620425518254837736900119641798530903020830296918966239402212146659911166801620543228755071500754616320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2852266130200100072496523520912978717180364859864614979409398117349903607139604327370320612148229489798726151172956529052167203565122940595324427803968562863307 : Int) * 872267288499 + (1 : Int) * 12319447814475343589112632218365368006540141839418279245633373213932843634340276765639655413134070715553303722267206847742918357166918205440000000000000000000000) * (36958343443426030767337896655096104019620425518254837736900119641798530903020830296918966239402212146659911166801620543228755071500754616320000000000000000000000 : Int) = (-8556798390557929783643513980736108983459003958826856820068330758981976534562237521766987919604101892525775960231365875316814612900691758105973283411905688589921 : Int) * 12319447814475343589112632218365368006540141839418279245633373213932843634340276765639655413134070715553303722267206847742918357166918205440000000000000000000000 * 872267288499 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P03LogY) * q11EdgeS000G006082P03LogP6) / ((1 : Rat) - (q11EdgeS000G006082P03LogY ^ 2))))) + ((q11EdgeS000G006082P03LogUp - q11EdgeS000G006082P03LogDown) / q11EdgeS000G006082P03LogDown)) = N3.frac (-8556798390557929783643513980736108983459003958826856820068330758981976534562237521766987919604101892525775960231365875316814612900691758105973283411905688589921) (36958343443426030767337896655096104019620425518254837736900119641798530903020830296918966239402212146659911166801620543228755071500754616320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G006082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36958343443426030767337896655096104019620425518254837736900119641798530903020830296918966239402212146659911166801620543228755071500754616320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (36958343443426030767337896655096104019620425518254837736900119641798530903020830296918966239402212146659911166801620543228755071500754616320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8556798390557929783643513980736108983459003958826856820068330758981976534562237521766987919604101892525775960231365875316814612900691758105973283411905688589921 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 36958343443426030767337896655096104019620425518254837736900119641798530903020830296918966239402212146659911166801620543228755071500754616320000000000000000000000) * (36958343443426030767337896655096104019620425518254837736900119641798530903020830296918966239402212146659911166801620543228755071500754616320000000000000000000000 : Int) = (42678344721395857856315285118511698298304311661515247196775525231696387850557441906388567898124713303901886816037063829643598381546302108775260186299682856413599 : Int) * 36958343443426030767337896655096104019620425518254837736900119641798530903020830296918966239402212146659911166801620543228755071500754616320000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P03LogY) * q11EdgeS000G006082P03LogP6) / ((1 : Rat) - (q11EdgeS000G006082P03LogY ^ 2))))) + ((q11EdgeS000G006082P03LogUp - q11EdgeS000G006082P03LogDown) / q11EdgeS000G006082P03LogDown)) + ((q11EdgeS000G006082P03LogK : Rat) * L2.hi)) = N3.frac (42678344721395857856315285118511698298304311661515247196775525231696387850557441906388567898124713303901886816037063829643598381546302108775260186299682856413599) (36958343443426030767337896655096104019620425518254837736900119641798530903020830296918966239402212146659911166801620543228755071500754616320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7391668688685206153467579331019220803924085103650967547380023928359706180604166059383793247880442429331982233360324108645751014300150923264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269681806682 : Int) * 7391668688685206153467579331019220803924085103650967547380023928359706180604166059383793247880442429331982233360324108645751014300150923264000000000000000000000 ≤ (8535668944251736423556740820081148550442713694038996734247284964496354974269960947553649412127604565933744460524782125148616439558273688535399032821457106073517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6675753279040806463123596314718129594059617399361160425774945618100010130305319618455160905740976741164523447485403213641379614962355525168352679054972595208192 rfl
  have hInt115 : (8535668944251736423556740820081148550442713694038996734247284964496354974269960947553649412127604565933744460524782125148616439558273688535399032821457106073517 : Int) * 1099511627776 < ((1269681806682 : Int)+1) * 7391668688685206153467579331019220803924085103650967547380023928359706180604166059383793247880442429331982233360324108645751014300150923264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715915409644399690343983016301091209864467704289807121605078310259696050298846440928632342139465688167458785874920895004371399337795398095647320945027404791807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P03LogY) * q11EdgeS000G006082P03LogP6) / ((1 : Rat) - (q11EdgeS000G006082P03LogY ^ 2))))) + ((q11EdgeS000G006082P03LogK : Rat) * L2.lo))) = N3.frac (1269681806682) 1099511627776 := root129_rdn_cert (1269681806682 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (36958343443426030767337896655096104019620425518254837736900119641798530903020830296918966239402212146659911166801620543228755071500754616320000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269681806687 : Int)-1) * 36958343443426030767337896655096104019620425518254837736900119641798530903020830296918966239402212146659911166801620543228755071500754616320000000000000000000000 < (42678344721395857856315285118511698298304311661515247196775525231696387850557441906388567898124713303901886816037063829643598381546302108775260186299682856413599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36371712185733518446768905875334271585948328422563290051541076017751912999972029040962543630276134625678037399746715462310520871415400480769311607877517992525823 rfl
  have hInt119 : (42678344721395857856315285118511698298304311661515247196775525231696387850557441906388567898124713303901886816037063829643598381546302108775260186299682856413599 : Int) * 1099511627776 ≤ (1269681806687 : Int) * 36958343443426030767337896655096104019620425518254837736900119641798530903020830296918966239402212146659911166801620543228755071500754616320000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586631257692512320568990779761832433672097095691547685359043624046617903048801255956422609126077520981873767054905080918234200085354135550688392122482007474176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P03LogY) * q11EdgeS000G006082P03LogP6) / ((1 : Rat) - (q11EdgeS000G006082P03LogY ^ 2))))) + ((q11EdgeS000G006082P03LogUp - q11EdgeS000G006082P03LogDown) / q11EdgeS000G006082P03LogDown)) + ((q11EdgeS000G006082P03LogK : Rat) * L2.hi))) = N3.frac (1269681806687) 1099511627776 := root129_rup_cert (1269681806687 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G006082P03LogPositive.lo = N3.frac (634840903341) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G006082P03LogPositive.hi = N3.frac (1269681806687) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269681806682 : Int) * 549755813888 = (634840903341 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P03LogY) * q11EdgeS000G006082P03LogP6) / ((1 : Rat) - (q11EdgeS000G006082P03LogY ^ 2))))) + ((q11EdgeS000G006082P03LogK : Rat) * L2.lo))) = q11EdgeS000G006082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269681806687 : Int) * 1099511627776 = (1269681806687 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G006082P03LogY * q11EdgeS000G006082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P03LogY) * q11EdgeS000G006082P03LogP6) / ((1 : Rat) - (q11EdgeS000G006082P03LogY ^ 2))))) + ((q11EdgeS000G006082P03LogUp - q11EdgeS000G006082P03LogDown) / q11EdgeS000G006082P03LogDown)) + ((q11EdgeS000G006082P03LogK : Rat) * L2.hi))) = q11EdgeS000G006082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G006082P03LogValue : QI := ⟨((634840903341 : Rat) / 549755813888), ((1269681806687 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082P03LogValue_exact : logI q11EdgeS000G006082P03LogArgument = q11EdgeS000G006082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082P03LogArgument q11EdgeS000G006082P03LogK q11EdgeS000G006082P03LogPositive q11EdgeS000G006082P03LogValue q11EdgeS000G006082P03LogK_exact q11EdgeS000G006082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P03LogArgument = N3.frac (4958511962324757501143284825170766785192241) (1562577672842953046441895075998175751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562577672842953046441895075998175751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562577672842953046441895075998175751562499 rfl
  have hInt7 : (0 : Int) * 1562577672842953046441895075998175751562500 < (4958511962324757501143284825170766785192241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4958511962324757501143284825170766785192240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P03LogPositive.lo = N3.frac (634840903341) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G006082P03LogPositive.hi = N3.frac (1269681806687) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G006082P03LogValue.lo = N3.frac (634840903341) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G006082P03LogValue.hi = N3.frac (1269681806687) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634840903341 : Int) * 549755813888 = (634840903341 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G006082P03LogPositive.lo = q11EdgeS000G006082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269681806687 : Int) * 1099511627776 = (1269681806687 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G006082P03LogPositive.hi = q11EdgeS000G006082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082P03AtanMagnitude : Rat := ((2226725915504167201671 : Rat) / 14270933637500000000)
def q11EdgeS000G006082P03AtanReduced : Rat := ((14270933637500000000 : Rat) / 2226725915504167201671)
def q11EdgeS000G006082P03AtanRatio : Rat := ((14270933637500000000 : Rat) / 2226725915504167201671)
def q11EdgeS000G006082P03AtanDown : Rat := ((7046694595 : Rat) / 1099511627776)
def q11EdgeS000G006082P03AtanUp : Rat := ((1761673649 : Rat) / 274877906944)
def q11EdgeS000G006082P03AtanIndex : Nat := 0
theorem q11EdgeS000G006082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082P03AtanArgument = q11EdgeS000G006082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082P03AtanArgument = N3.frac (2226725915504167201671) (14270933637500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14270933637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14270933637499999999 rfl
  have hInt5 : (0 : Int) * 14270933637500000000 ≤ (2226725915504167201671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226725915504167201671 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082P03AtanMagnitude = N3.frac (2226725915504167201671) (14270933637500000000) := rfl
  have hInt8 : (14270933637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14270933637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226725915504167201671 : Int) * 14270933637500000000 = (2226725915504167201671 : Int) * 14270933637500000000 := rfl
  have hBridge11 : q11EdgeS000G006082P03AtanArgument = q11EdgeS000G006082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082P03AtanMagnitude = q11EdgeS000G006082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G006082P03AtanMagnitude = N3.frac (2226725915504167201671) (14270933637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14270933637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14270933637499999999 rfl
  have hInt5 : (1 : Int) * 14270933637500000000 < (2226725915504167201671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2212454981866667201670 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14270933637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2226725915504167201671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226725915504167201671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14270933637500000000 * (2226725915504167201671 : Int) = (14270933637500000000 : Int) * 1 * (2226725915504167201671 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082P03AtanMagnitude) = N3.frac (14270933637500000000) (2226725915504167201671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082P03AtanReduced = N3.frac (14270933637500000000) (2226725915504167201671) := rfl
  have hInt14 : (2226725915504167201671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2226725915504167201671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14270933637500000000 : Int) * 2226725915504167201671 = (14270933637500000000 : Int) * 2226725915504167201671 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082P03AtanMagnitude) = q11EdgeS000G006082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082P03AtanIndex_exact : atIdx q11EdgeS000G006082P03AtanReduced = q11EdgeS000G006082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G006082P03AtanReduced = N3.frac (14270933637500000000) (2226725915504167201671) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2226725915504167201671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226725915504167201670 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14270933637500000000 : Int) * 8 < (1 : Int) * 2226725915504167201671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2112558446404167201670 rfl
  have hBridge13 : q11EdgeS000G006082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082P03AtanIndex]
theorem q11EdgeS000G006082P03AtanRatio_exact : (q11EdgeS000G006082P03AtanReduced - (q11EdgeS000G006082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082P03AtanReduced * ((q11EdgeS000G006082P03AtanIndex : Rat) / 4)) = q11EdgeS000G006082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G006082P03AtanReduced = N3.frac (14270933637500000000) (2226725915504167201671) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2226725915504167201671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2226725915504167201671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14270933637500000000 : Int) * 1 - (0 : Int) * 2226725915504167201671) * (2226725915504167201671 : Int) = (14270933637500000000 : Int) * 2226725915504167201671 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082P03AtanReduced - ((q11EdgeS000G006082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (14270933637500000000) (2226725915504167201671) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2226725915504167201671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14270933637500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2226725915504167201671 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082P03AtanReduced * ((q11EdgeS000G006082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082P03AtanReduced * ((q11EdgeS000G006082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2226725915504167201671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2226725915504167201671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14270933637500000000 : Int) * 1 * (2226725915504167201671 : Int) = (14270933637500000000 : Int) * 2226725915504167201671 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P03AtanReduced - ((q11EdgeS000G006082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P03AtanReduced * ((q11EdgeS000G006082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14270933637500000000) (2226725915504167201671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082P03AtanRatio = N3.frac (14270933637500000000) (2226725915504167201671) := rfl
  have hInt35 : (2226725915504167201671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2226725915504167201671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14270933637500000000 : Int) * 2226725915504167201671 = (14270933637500000000 : Int) * 2226725915504167201671 := rfl
  have hBridge38 : ((q11EdgeS000G006082P03AtanReduced - ((q11EdgeS000G006082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P03AtanReduced * ((q11EdgeS000G006082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082P03AtanDown_exact : rdn q11EdgeS000G006082P03AtanRatio = q11EdgeS000G006082P03AtanDown := by
  have hBridge1 : q11EdgeS000G006082P03AtanRatio = N3.frac (14270933637500000000) (2226725915504167201671) := rfl
  have hInt2 : 0 < (2226725915504167201671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7046694595 : Int) * 2226725915504167201671 ≤ (14270933637500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321255995208689331755 rfl
  have hInt4 : (14270933637500000000 : Int) * 1099511627776 < ((7046694595 : Int)+1) * 2226725915504167201671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1905469920295477869915 rfl
  have hBridge5 : (rdn q11EdgeS000G006082P03AtanRatio) = N3.frac (7046694595) 1099511627776 := root129_rdn_cert (7046694595 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7046694595 : Int) * 1099511627776 = (7046694595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082P03AtanRatio) = q11EdgeS000G006082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082P03AtanUp_exact : rup q11EdgeS000G006082P03AtanRatio = q11EdgeS000G006082P03AtanUp := by
  have hBridge1 : q11EdgeS000G006082P03AtanRatio = N3.frac (14270933637500000000) (2226725915504167201671) := rfl
  have hInt2 : 0 < (2226725915504167201671 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7046694596 : Int)-1) * 2226725915504167201671 < (14270933637500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321255995208689331754 rfl
  have hInt4 : (14270933637500000000 : Int) * 1099511627776 ≤ (7046694596 : Int) * 2226725915504167201671 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1905469920295477869916 rfl
  have hBridge5 : (rup q11EdgeS000G006082P03AtanRatio) = N3.frac (7046694596) 1099511627776 := root129_rup_cert (7046694596 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P03AtanUp = N3.frac (1761673649) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7046694596 : Int) * 274877906944 = (1761673649 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082P03AtanRatio) = q11EdgeS000G006082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082P03AtanH0 : Rat := ((1789474665248848757515767962162560161547841259207273794934335592485028585935475192641504299931267378692082809359929068930793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G006082P03AtanH1 : Rat := ((493400845668094947186848093534218222828690487912962415597818469039334359491016176438955786242604191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G006082P03AtanH2 : Rat := ((1224389093806920548477578066107648482672186339177145615430900163573395424893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G006082P03AtanH3 : Rat := ((144684039917590444960547222337176301550926262377199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G006082P03AtanH4 : Rat := ((13297737112618484101841711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G006082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P03AtanP1 : Rat := ((49655904715202214025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G006082P03AtanP2 : Rat := ((2465708873085241471939914146261906700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G006082P03AtanP3 : Rat := ((122437004857349379519119503898199707158125089804982851265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G006082P03AtanP4 : Rat := ((6079720246811291436426919775130889438024021050445312180517844202332273375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G006082P03AtanP5 : Rat := ((301894009270747174855292313071656591653801999217159455297518225686630587358204824290934949228515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G006082P03AtanP6 : Rat := ((14990820158438595554207864112342996133540636133419871214029615653193712628190454288201799991448822362985340664306640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G006082P03AtanH6_exact : hsum (-q11EdgeS000G006082P03AtanDown ^ 2) 6 0 = q11EdgeS000G006082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge8 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (-49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082P03AtanH5_exact : hsum (-q11EdgeS000G006082P03AtanDown ^ 2) 5 1 = q11EdgeS000G006082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge8 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (-49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-49655904715202214025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH6)) = q11EdgeS000G006082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P03AtanDown ^ 2) 5 0 q11EdgeS000G006082P03AtanH6 q11EdgeS000G006082P03AtanH5 q11EdgeS000G006082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_397e9496d0cb7d64 : q11EdgeS000G006082P03AtanH4 = N3.frac (13297737112618484101841711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanH4_exact : hsum (-q11EdgeS000G006082P03AtanDown ^ 2) 4 2 = q11EdgeS000G006082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge8 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (-49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P03AtanH4 = N3.frac (13297737112618484101841711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_397e9496d0cb7d64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-49655904715202214025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-49655904715202214025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH5) = N3.frac (-49655904715202214025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-49655904715202214025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297737112618484101841711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH5)) = N3.frac (13297737112618484101841711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297737112618484101841711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297737112618484101841711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH5)) = q11EdgeS000G006082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P03AtanDown ^ 2) 4 1 q11EdgeS000G006082P03AtanH5 q11EdgeS000G006082P03AtanH4 q11EdgeS000G006082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ecbd828d457ac813 : q11EdgeS000G006082P03AtanH3 = N3.frac (144684039917590444960547222337176301550926262377199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanH3_exact : hsum (-q11EdgeS000G006082P03AtanDown ^ 2) 3 3 = q11EdgeS000G006082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge8 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (-49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P03AtanH3 = N3.frac (144684039917590444960547222337176301550926262377199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ecbd828d457ac813
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P03AtanH4 = N3.frac (13297737112618484101841711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_397e9496d0cb7d64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-49655904715202214025 : Int) * (13297737112618484101841711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-660311166991991659653728819388199287294196775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH4) = N3.frac (-660311166991991659653728819388199287294196775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-660311166991991659653728819388199287294196775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144684039917590444960547222337176301550926262377199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH4)) = N3.frac (144684039917590444960547222337176301550926262377199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144684039917590444960547222337176301550926262377199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144684039917590444960547222337176301550926262377199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH4)) = q11EdgeS000G006082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P03AtanDown ^ 2) 3 2 q11EdgeS000G006082P03AtanH4 q11EdgeS000G006082P03AtanH3 q11EdgeS000G006082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fe2c83b6f1935479 : q11EdgeS000G006082P03AtanH2 = N3.frac (1224389093806920548477578066107648482672186339177145615430900163573395424893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanH2_exact : hsum (-q11EdgeS000G006082P03AtanDown ^ 2) 2 4 = q11EdgeS000G006082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge8 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (-49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P03AtanH2 = N3.frac (1224389093806920548477578066107648482672186339177145615430900163573395424893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fe2c83b6f1935479
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P03AtanH3 = N3.frac (144684039917590444960547222337176301550926262377199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ecbd828d457ac813
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-49655904715202214025 : Int) * (144684039917590444960547222337176301550926262377199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-7184416899958384729420381438809759252000271531664509474586784478015975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH3) = N3.frac (-7184416899958384729420381438809759252000271531664509474586784478015975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-7184416899958384729420381438809759252000271531664509474586784478015975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224389093806920548477578066107648482672186339177145615430900163573395424893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH3)) = N3.frac (1224389093806920548477578066107648482672186339177145615430900163573395424893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224389093806920548477578066107648482672186339177145615430900163573395424893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224389093806920548477578066107648482672186339177145615430900163573395424893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH3)) = q11EdgeS000G006082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P03AtanDown ^ 2) 2 3 q11EdgeS000G006082P03AtanH3 q11EdgeS000G006082P03AtanH2 q11EdgeS000G006082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0e565d9aaaf9f8ec : q11EdgeS000G006082P03AtanH1 = N3.frac (493400845668094947186848093534218222828690487912962415597818469039334359491016176438955786242604191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanH1_exact : hsum (-q11EdgeS000G006082P03AtanDown ^ 2) 1 5 = q11EdgeS000G006082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge8 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (-49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P03AtanH1 = N3.frac (493400845668094947186848093534218222828690487912962415597818469039334359491016176438955786242604191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e565d9aaaf9f8ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P03AtanH2 = N3.frac (1224389093806920548477578066107648482672186339177145615430900163573395424893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fe2c83b6f1935479
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-49655904715202214025 : Int) * (1224389093806920548477578066107648482672186339177145615430900163573395424893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-12159629635281846401920590948315644534256751424374259948142367598397164311790616348455839744865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH2) = N3.frac (-12159629635281846401920590948315644534256751424374259948142367598397164311790616348455839744865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-12159629635281846401920590948315644534256751424374259948142367598397164311790616348455839744865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493400845668094947186848093534218222828690487912962415597818469039334359491016176438955786242604191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH2)) = N3.frac (493400845668094947186848093534218222828690487912962415597818469039334359491016176438955786242604191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493400845668094947186848093534218222828690487912962415597818469039334359491016176438955786242604191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493400845668094947186848093534218222828690487912962415597818469039334359491016176438955786242604191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH2)) = q11EdgeS000G006082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P03AtanDown ^ 2) 1 4 q11EdgeS000G006082P03AtanH2 q11EdgeS000G006082P03AtanH1 q11EdgeS000G006082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5048a54392bb5222 : q11EdgeS000G006082P03AtanH0 = N3.frac (1789474665248848757515767962162560161547841259207273794934335592485028585935475192641504299931267378692082809359929068930793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanH0_exact : hsum (-q11EdgeS000G006082P03AtanDown ^ 2) 0 6 = q11EdgeS000G006082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge8 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (-49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P03AtanH0 = N3.frac (1789474665248848757515767962162560161547841259207273794934335592485028585935475192641504299931267378692082809359929068930793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5048a54392bb5222
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P03AtanH1 = N3.frac (493400845668094947186848093534218222828690487912962415597818469039334359491016176438955786242604191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0e565d9aaaf9f8ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-49655904715202214025 : Int) * (493400845668094947186848093534218222828690487912962415597818469039334359491016176438955786242604191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-24500265378895115784024035527067362644855223378099457311341597640216122195755236839929891868138492998088817184943978775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH1) = N3.frac (-24500265378895115784024035527067362644855223378099457311341597640216122195755236839929891868138492998088817184943978775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-24500265378895115784024035527067362644855223378099457311341597640216122195755236839929891868138492998088817184943978775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789474665248848757515767962162560161547841259207273794934335592485028585935475192641504299931267378692082809359929068930793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH1)) = N3.frac (1789474665248848757515767962162560161547841259207273794934335592485028585935475192641504299931267378692082809359929068930793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789474665248848757515767962162560161547841259207273794934335592485028585935475192641504299931267378692082809359929068930793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789474665248848757515767962162560161547841259207273794934335592485028585935475192641504299931267378692082809359929068930793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P03AtanDown ^ 2)) * q11EdgeS000G006082P03AtanH1)) = q11EdgeS000G006082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P03AtanDown ^ 2) 0 5 q11EdgeS000G006082P03AtanH1 q11EdgeS000G006082P03AtanH0 q11EdgeS000G006082P03AtanH1_exact hBridge33
theorem q11EdgeS000G006082P03AtanP0_exact : (q11EdgeS000G006082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G006082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb8f1ed852a215b9 : q11EdgeS000G006082P03AtanP1 = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanP1_exact : (q11EdgeS000G006082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G006082P03AtanP1 = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb8f1ed852a215b9
  have hBridge2 : q11EdgeS000G006082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge10 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (49655904715202214025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P03AtanP0 * (q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49655904715202214025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (49655904715202214025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P03AtanP0 * (q11EdgeS000G006082P03AtanDown ^ 2)) = q11EdgeS000G006082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P03AtanDown ^ 2) 0 q11EdgeS000G006082P03AtanP0 q11EdgeS000G006082P03AtanP1 q11EdgeS000G006082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0debdf83c73bdac7 : q11EdgeS000G006082P03AtanP2 = N3.frac (2465708873085241471939914146261906700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanP2_exact : (q11EdgeS000G006082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G006082P03AtanP2 = N3.frac (2465708873085241471939914146261906700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0debdf83c73bdac7
  have hBridge2 : q11EdgeS000G006082P03AtanP1 = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb8f1ed852a215b9
  have hBridge3 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge10 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49655904715202214025 : Int) * (49655904715202214025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2465708873085241471939914146261906700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P03AtanP1 * (q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (2465708873085241471939914146261906700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2465708873085241471939914146261906700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2465708873085241471939914146261906700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P03AtanP1 * (q11EdgeS000G006082P03AtanDown ^ 2)) = q11EdgeS000G006082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P03AtanDown ^ 2) 1 q11EdgeS000G006082P03AtanP1 q11EdgeS000G006082P03AtanP2 q11EdgeS000G006082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f7bd1cedd9b91d2 : q11EdgeS000G006082P03AtanP3 = N3.frac (122437004857349379519119503898199707158125089804982851265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanP3_exact : (q11EdgeS000G006082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G006082P03AtanP3 = N3.frac (122437004857349379519119503898199707158125089804982851265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f7bd1cedd9b91d2
  have hBridge2 : q11EdgeS000G006082P03AtanP2 = N3.frac (2465708873085241471939914146261906700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0debdf83c73bdac7
  have hBridge3 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge10 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2465708873085241471939914146261906700625 : Int) * (49655904715202214025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (122437004857349379519119503898199707158125089804982851265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P03AtanP2 * (q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (122437004857349379519119503898199707158125089804982851265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122437004857349379519119503898199707158125089804982851265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (122437004857349379519119503898199707158125089804982851265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P03AtanP2 * (q11EdgeS000G006082P03AtanDown ^ 2)) = q11EdgeS000G006082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P03AtanDown ^ 2) 2 q11EdgeS000G006082P03AtanP2 q11EdgeS000G006082P03AtanP3 q11EdgeS000G006082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a657dc7fdcb4cc55 : q11EdgeS000G006082P03AtanP4 = N3.frac (6079720246811291436426919775130889438024021050445312180517844202332273375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanP4_exact : (q11EdgeS000G006082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G006082P03AtanP4 = N3.frac (6079720246811291436426919775130889438024021050445312180517844202332273375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a657dc7fdcb4cc55
  have hBridge2 : q11EdgeS000G006082P03AtanP3 = N3.frac (122437004857349379519119503898199707158125089804982851265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7f7bd1cedd9b91d2
  have hBridge3 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge10 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122437004857349379519119503898199707158125089804982851265625 : Int) * (49655904715202214025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6079720246811291436426919775130889438024021050445312180517844202332273375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P03AtanP3 * (q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (6079720246811291436426919775130889438024021050445312180517844202332273375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6079720246811291436426919775130889438024021050445312180517844202332273375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6079720246811291436426919775130889438024021050445312180517844202332273375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P03AtanP3 * (q11EdgeS000G006082P03AtanDown ^ 2)) = q11EdgeS000G006082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P03AtanDown ^ 2) 3 q11EdgeS000G006082P03AtanP3 q11EdgeS000G006082P03AtanP4 q11EdgeS000G006082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d997470e063de023 : q11EdgeS000G006082P03AtanP5 = N3.frac (301894009270747174855292313071656591653801999217159455297518225686630587358204824290934949228515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanP5_exact : (q11EdgeS000G006082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G006082P03AtanP5 = N3.frac (301894009270747174855292313071656591653801999217159455297518225686630587358204824290934949228515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d997470e063de023
  have hBridge2 : q11EdgeS000G006082P03AtanP4 = N3.frac (6079720246811291436426919775130889438024021050445312180517844202332273375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a657dc7fdcb4cc55
  have hBridge3 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge10 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6079720246811291436426919775130889438024021050445312180517844202332273375390625 : Int) * (49655904715202214025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (301894009270747174855292313071656591653801999217159455297518225686630587358204824290934949228515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P03AtanP4 * (q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (301894009270747174855292313071656591653801999217159455297518225686630587358204824290934949228515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301894009270747174855292313071656591653801999217159455297518225686630587358204824290934949228515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (301894009270747174855292313071656591653801999217159455297518225686630587358204824290934949228515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P03AtanP4 * (q11EdgeS000G006082P03AtanDown ^ 2)) = q11EdgeS000G006082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P03AtanDown ^ 2) 4 q11EdgeS000G006082P03AtanP4 q11EdgeS000G006082P03AtanP5 q11EdgeS000G006082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9f39996bf02cbd60 : q11EdgeS000G006082P03AtanP6 = N3.frac (14990820158438595554207864112342996133540636133419871214029615653193712628190454288201799991448822362985340664306640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanP6_exact : (q11EdgeS000G006082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G006082P03AtanP6 = N3.frac (14990820158438595554207864112342996133540636133419871214029615653193712628190454288201799991448822362985340664306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9f39996bf02cbd60
  have hBridge2 : q11EdgeS000G006082P03AtanP5 = N3.frac (301894009270747174855292313071656591653801999217159455297518225686630587358204824290934949228515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d997470e063de023
  have hBridge3 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7046694595 : Int) * (7046694595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (49655904715202214025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P03AtanDown ^ 2) = (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanDown) := pow_two q11EdgeS000G006082P03AtanDown
  have hBridge10 : (q11EdgeS000G006082P03AtanDown ^ 2) = N3.frac (49655904715202214025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301894009270747174855292313071656591653801999217159455297518225686630587358204824290934949228515625 : Int) * (49655904715202214025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14990820158438595554207864112342996133540636133419871214029615653193712628190454288201799991448822362985340664306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P03AtanP5 * (q11EdgeS000G006082P03AtanDown ^ 2)) = N3.frac (14990820158438595554207864112342996133540636133419871214029615653193712628190454288201799991448822362985340664306640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14990820158438595554207864112342996133540636133419871214029615653193712628190454288201799991448822362985340664306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14990820158438595554207864112342996133540636133419871214029615653193712628190454288201799991448822362985340664306640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P03AtanP5 * (q11EdgeS000G006082P03AtanDown ^ 2)) = q11EdgeS000G006082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P03AtanDown ^ 2) 5 q11EdgeS000G006082P03AtanP5 q11EdgeS000G006082P03AtanP6 q11EdgeS000G006082P03AtanP5_exact hBridge19
def q11EdgeS000G006082P03AtanSeries : QI := ⟨((198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105 : Rat) / (9009 * 2 ^ 520)), ((198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G006082P03AtanShifted : QI := ⟨((198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105 : Rat) / (9009 * 2 ^ 520)), ((198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G006082P03AtanPositive : QI := ⟨((4613374931144648984264580325335342316196026184522823470528621165648248513721388551279990425047232917828397351414791567581845307498232629469380922740625778179260128630267093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4613374931147331081970841881909135688393045389689686075906894271713146102999067674554692373003245077335938311175406290698319608629518117866700028005571165831142557615117655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G006082P03AtanValue : QI := ⟨((430015557015 : Rat) / 274877906944), ((860031114031 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_add4839c880d2a4d : q11EdgeS000G006082P03AtanSeries.lo = N3.frac (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_195d5762b8c448d8 : q11EdgeS000G006082P03AtanSeries.hi = N3.frac (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanSeries_exact : atser q11EdgeS000G006082P03AtanRatio = q11EdgeS000G006082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082P03AtanRatio q11EdgeS000G006082P03AtanDown q11EdgeS000G006082P03AtanUp q11EdgeS000G006082P03AtanH0 q11EdgeS000G006082P03AtanP6 q11EdgeS000G006082P03AtanSeries
    q11EdgeS000G006082P03AtanDown_exact q11EdgeS000G006082P03AtanUp_exact q11EdgeS000G006082P03AtanH0_exact q11EdgeS000G006082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P03AtanDown = N3.frac (7046694595) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082P03AtanUp = N3.frac (1761673649) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G006082P03AtanH0 = N3.frac (1789474665248848757515767962162560161547841259207273794934335592485028585935475192641504299931267378692082809359929068930793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5048a54392bb5222
  have hBridge7 : q11EdgeS000G006082P03AtanP6 = N3.frac (14990820158438595554207864112342996133540636133419871214029615653193712628190454288201799991448822362985340664306640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9f39996bf02cbd60
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (7046694595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7046694595 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (7046694595 : Int) * (1789474665248848757515767962162560161547841259207273794934335592485028585935475192641504299931267378692082809359929068930793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (12609881451498496869558827726245077201741499835173890235448920999480373554932006058743472122994920708929318102009027579618001462163835 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanH0) = N3.frac (12609881451498496869558827726245077201741499835173890235448920999480373554932006058743472122994920708929318102009027579618001462163835) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7046694595 : Int) * (14990820158438595554207864112342996133540636133419871214029615653193712628190454288201799991448822362985340664306640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (105635731385086294931227585546941863640326698854231505349498580793287529265052918863266196269013462764363928123403313914794921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanP6) = N3.frac (105635731385086294931227585546941863640326698854231505349498580793287529265052918863266196269013462764363928123403313914794921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (105635731385086294931227585546941863640326698854231505349498580793287529265052918863266196269013462764363928123403313914794921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (105635731385086294931227585546941863640326698854231505349498580793287529265052918863266196269013462764363928123403313914794921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanP6) / (13 : Rat)) = N3.frac (105635731385086294931227585546941863640326698854231505349498580793287529265052918863266196269013462764363928123403313914794921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((12609881451498496869558827726245077201741499835173890235448920999480373554932006058743472122994920708929318102009027579618001462163835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (105635731385086294931227585546941863640326698854231505349498580793287529265052918863266196269013462764363928123403313914794921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanH0) - ((q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanP6) / (13 : Rat))) = N3.frac (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((12609881451498496869558827726245077201741499835173890235448920999480373554932006058743472122994920708929318102009027579618001462163835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (105635731385086294931227585546941863640326698854231505349498580793287529265052918863266196269013462764363928123403313914794921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (198177346496949691754708537664340249827623724732437089730015082940263929844303250706743512615777280814192468255705904139118015841475215749448077013427759343855 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanH0) + ((q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanP6) / (13 : Rat))) = N3.frac (198177346496949691754708537664340249827623724732437089730015082940263929844303250706743512615777280814192468255705904139118015841475215749448077013427759343855) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1761673649 : Int) * 1099511627776 - (7046694595 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G006082P03AtanUp - q11EdgeS000G006082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((198177346496949691754708537664340249827623724732437089730015082940263929844303250706743512615777280814192468255705904139118015841475215749448077013427759343855 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanH0) + ((q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P03AtanUp - q11EdgeS000G006082P03AtanDown)) = N3.frac (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082P03AtanSeries.lo = N3.frac (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_add4839c880d2a4d
  have hBridge52 : q11EdgeS000G006082P03AtanSeries.hi = N3.frac (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_195d5762b8c448d8
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanH0) - ((q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanP6) / (13 : Rat))) = q11EdgeS000G006082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanH0) + ((q11EdgeS000G006082P03AtanDown * q11EdgeS000G006082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P03AtanUp - q11EdgeS000G006082P03AtanDown)) = q11EdgeS000G006082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0b71a09e49fb8900 : q11EdgeS000G006082P03AtanShifted.lo = N3.frac (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3acd923649d0fc8 : q11EdgeS000G006082P03AtanShifted.hi = N3.frac (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanShifted_exact : atanS q11EdgeS000G006082P03AtanReduced = q11EdgeS000G006082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082P03AtanReduced q11EdgeS000G006082P03AtanRatio q11EdgeS000G006082P03AtanIndex q11EdgeS000G006082P03AtanSeries q11EdgeS000G006082P03AtanShifted
    q11EdgeS000G006082P03AtanIndex_exact q11EdgeS000G006082P03AtanRatio_exact q11EdgeS000G006082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P03AtanSeries.lo = N3.frac (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_add4839c880d2a4d
  have hBridge5 : q11EdgeS000G006082P03AtanSeries.hi = N3.frac (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_195d5762b8c448d8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082P03AtanSeries.lo) = N3.frac (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082P03AtanSeries.hi) = N3.frac (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082P03AtanShifted.lo = N3.frac (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b71a09e49fb8900
  have hBridge17 : q11EdgeS000G006082P03AtanShifted.hi = N3.frac (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3acd923649d0fc8
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082P03AtanSeries.lo) = q11EdgeS000G006082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082P03AtanSeries.hi) = q11EdgeS000G006082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_07fdf539ca975cc7 : q11EdgeS000G006082P03AtanPositive.lo = N3.frac (4613374931144648984264580325335342316196026184522823470528621165648248513721388551279990425047232917828397351414791567581845307498232629469380922740625778179260128630267093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68de1ed37e24dc31 : q11EdgeS000G006082P03AtanPositive.hi = N3.frac (4613374931147331081970841881909135688393045389689686075906894271713146102999067674554692373003245077335938311175406290698319608629518117866700028005571165831142557615117655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P03AtanPositive_exact : atanP q11EdgeS000G006082P03AtanMagnitude = q11EdgeS000G006082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082P03AtanMagnitude q11EdgeS000G006082P03AtanReduced q11EdgeS000G006082P03AtanShifted q11EdgeS000G006082P03AtanPositive
    q11EdgeS000G006082P03AtanReduced_exact q11EdgeS000G006082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P03AtanMagnitude = N3.frac (2226725915504167201671) (14270933637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14270933637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14270933637499999999 rfl
  have hInt7 : (1 : Int) * 14270933637500000000 < (2226725915504167201671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2212454981866667201670 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082P03AtanShifted.lo = N3.frac (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b71a09e49fb8900
  have hBridge24 : q11EdgeS000G006082P03AtanShifted.hi = N3.frac (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3acd923649d0fc8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (198177346525073524444505311676857059270830359980926210397283808038354074893568224701770781087441118496691467423884784961590768107140306562342785175752127539439 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4613374931144648984264580325335342316196026184522823470528621165648248513721388551279990425047232917828397351414791567581845307498232629469380922740625778179260128630267093057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P03AtanShifted.hi) = N3.frac (4613374931144648984264580325335342316196026184522823470528621165648248513721388551279990425047232917828397351414791567581845307498232629469380922740625778179260128630267093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (198177346496949691754708537517929126127894119957755656161953659934771125232338384292338479636280765252829122711218956110265356450066811370411083927521997625105 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4613374931147331081970841881909135688393045389689686075906894271713146102999067674554692373003245077335938311175406290698319608629518117866700028005571165831142557615117655999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P03AtanShifted.lo) = N3.frac (4613374931147331081970841881909135688393045389689686075906894271713146102999067674554692373003245077335938311175406290698319608629518117866700028005571165831142557615117655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082P03AtanPositive.lo = N3.frac (4613374931144648984264580325335342316196026184522823470528621165648248513721388551279990425047232917828397351414791567581845307498232629469380922740625778179260128630267093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07fdf539ca975cc7
  have hBridge46 : q11EdgeS000G006082P03AtanPositive.hi = N3.frac (4613374931147331081970841881909135688393045389689686075906894271713146102999067674554692373003245077335938311175406290698319608629518117866700028005571165831142557615117655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68de1ed37e24dc31
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4613374931144648984264580325335342316196026184522823470528621165648248513721388551279990425047232917828397351414791567581845307498232629469380922740625778179260128630267093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4613374931144648984264580325335342316196026184522823470528621165648248513721388551279990425047232917828397351414791567581845307498232629469380922740625778179260128630267093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P03AtanShifted.hi) = q11EdgeS000G006082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4613374931147331081970841881909135688393045389689686075906894271713146102999067674554692373003245077335938311175406290698319608629518117866700028005571165831142557615117655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4613374931147331081970841881909135688393045389689686075906894271713146102999067674554692373003245077335938311175406290698319608629518117866700028005571165831142557615117655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P03AtanShifted.lo) = q11EdgeS000G006082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082P03AtanValue_exact : atanI q11EdgeS000G006082P03AtanArgument = q11EdgeS000G006082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082P03AtanArgument q11EdgeS000G006082P03AtanMagnitude q11EdgeS000G006082P03AtanPositive q11EdgeS000G006082P03AtanValue
    q11EdgeS000G006082P03AtanMagnitude_exact q11EdgeS000G006082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P03AtanArgument = N3.frac (2226725915504167201671) (14270933637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14270933637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14270933637499999999 rfl
  have hInt7 : (0 : Int) * 14270933637500000000 ≤ (2226725915504167201671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226725915504167201671 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P03AtanPositive.lo = N3.frac (4613374931144648984264580325335342316196026184522823470528621165648248513721388551279990425047232917828397351414791567581845307498232629469380922740625778179260128630267093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07fdf539ca975cc7
  have hBridge10 : q11EdgeS000G006082P03AtanPositive.hi = N3.frac (4613374931147331081970841881909135688393045389689686075906894271713146102999067674554692373003245077335938311175406290698319608629518117866700028005571165831142557615117655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68de1ed37e24dc31
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1720062228060 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4613374931144648984264580325335342316196026184522823470528621165648248513721388551279990425047232917828397351414791567581845307498232629469380922740625778179260128630267093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 85206936814481635159938326458781506952676230154706458036267912750636481252507501603865232455071058517268571535558329002568126429637903251120263152920049600112748749737951232 rfl
  have hInt13 : (4613374931144648984264580325335342316196026184522823470528621165648248513721388551279990425047232917828397351414791567581845307498232629469380922740625778179260128630267093057 : Int) * 1099511627776 < ((1720062228060 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2863790661839152575534944271413202569279296589125490610809229280767170455928463804890472793721335996659965242194960538969635699992550247350623407352348788799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G006082P03AtanPositive.lo) = N3.frac (1720062228060) 1099511627776 := root129_rdn_cert (1720062228060 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1720062228062 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4613374931147331081970841881909135688393045389689686075906894271713146102999067674554692373003245077335938311175406290698319608629518117866700028005571165831142557615117655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 85206953026767400528119856011605078871516345283904462489817000672086439251642593462492752063979216726844265991233939962069927110940617013371521512231134905878453218101428223 rfl
  have hInt17 : (4613374931147331081970841881909135688393045389689686075906894271713146102999067674554692373003245077335938311175406290698319608629518117866700028005571165831142557615117655999 : Int) * 1099511627776 ≤ (1720062228062 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2863790645626866810166762741860378997360456473996292606355680192845720497929328713031845274112427838450389547739284928010133899311247533588372148993037703494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G006082P03AtanPositive.hi) = N3.frac (1720062228062) 1099511627776 := root129_rup_cert (1720062228062 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082P03AtanValue.lo = N3.frac (430015557015) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G006082P03AtanValue.hi = N3.frac (860031114031) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720062228060 : Int) * 274877906944 = (430015557015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082P03AtanPositive.lo) = q11EdgeS000G006082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720062228062 : Int) * 549755813888 = (860031114031 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082P03AtanPositive.hi) = q11EdgeS000G006082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082P03 : EV := ⟨⟨((-202024468755 : Rat) / 274877906944), ((-808097875015 : Rat) / 1099511627776)⟩, ⟨((634840903341 : Rat) / 1099511627776), ((1269681806687 : Rat) / 2199023255552)⟩, ⟨((430015557015 : Rat) / 274877906944), ((860031114031 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G006082P03AtU_exact : edge q11EdgeS000G006082P03U q11EdgeS000G006082Y = q11EdgeS000G006082P03 := by
  refine q11Edge082_exact q11EdgeS000G006082P03U q11EdgeS000G006082Y q11EdgeS000G006082P03LogArgument q11EdgeS000G006082P03AtanArgument q11EdgeS000G006082P03LogValue q11EdgeS000G006082P03AtanValue q11EdgeS000G006082P03
    q11EdgeS000G006082P03LogArgument_exact q11EdgeS000G006082P03AtanArgument_exact q11EdgeS000G006082P03LogValue_exact q11EdgeS000G006082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P03U = N3.frac (2226725915504167201671) (1250031068751074301250) := rfl
  have hBridge5 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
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
  have hInt17 : 0 < (1250031068751074301250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250031068751074301249 rfl
  have hInt18 : (0 : Int) * 1250031068751074301250 ≤ (2226725915504167201671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226725915504167201671 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082P03LogValue.lo = N3.frac (634840903341) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G006082P03LogValue.hi = N3.frac (1269681806687) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634840903341 : Int) * (1099511627776 : Int) = (634840903341 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.lo) = N3.frac (634840903341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269681806687 : Int) * (2199023255552 : Int) = (1269681806687 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.hi) = N3.frac (1269681806687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082P03AtanValue.lo = N3.frac (430015557015) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G006082P03AtanValue.hi = N3.frac (860031114031) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634840903341 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464670724435 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464670724435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250031068751074301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (274884739034613334463221858304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226725915504167201671 : Int) * (-464670724435 : Int) * (274884739034613334463221858304000 : Int) = (-206938868855101994372366062506177 : Int) * 1250031068751074301250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.lo) - (1 : Rat))) = N3.frac (-206938868855101994372366062506177) (274884739034613334463221858304000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147537023707916675493920768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (430015557015 : Int) * (2147537023707916675493920768 : Int) = (38354521732835391200390625 : Int) * 1000024855000859441 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082P03AtanValue.lo) = N3.frac (38354521732835391200390625) (2147537023707916675493920768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (274884739034613334463221858304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147537023707916675493920768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (274884739034613334463221858304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-206938868855101994372366062506177 : Int) * 2147537023707916675493920768 + (38354521732835391200390625 : Int) * 274884739034613334463221858304000) * (274884739034613334463221858304000 : Int) = (-202029490073299064298716062506177 : Int) * 274884739034613334463221858304000 * 2147537023707916675493920768 := rfl
  have hBridge57 : ((q11EdgeS000G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P03AtanValue.lo)) = N3.frac (-202029490073299064298716062506177) (274884739034613334463221858304000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269681806687 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929341448865 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929341448865) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250031068751074301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (549769478069226668926443716608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226725915504167201671 : Int) * (-929341448865 : Int) * (549769478069226668926443716608000 : Int) = (-413877737707977262829227957810683 : Int) * 1250031068751074301250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.hi) - (1 : Rat))) = N3.frac (-413877737707977262829227957810683) (549769478069226668926443716608000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295074047415833350987841536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (860031114031 : Int) * (4295074047415833350987841536 : Int) = (76709043465759975736015625 : Int) * 1000024855000859441 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082P03AtanValue.hi) = N3.frac (76709043465759975736015625) (4295074047415833350987841536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549769478069226668926443716608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295074047415833350987841536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (549769478069226668926443716608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-413877737707977262829227957810683 : Int) * 4295074047415833350987841536 + (76709043465759975736015625 : Int) * 549769478069226668926443716608000) * (549769478069226668926443716608000 : Int) = (-404058980144359985935017957810683 : Int) * 549769478069226668926443716608000 * 4295074047415833350987841536 := rfl
  have hBridge77 : ((q11EdgeS000G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P03AtanValue.hi)) = N3.frac (-404058980144359985935017957810683) (549769478069226668926443716608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (274884739034613334463221858304000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-808097875020 : Int) * 274884739034613334463221858304000 ≤ (-202029490073299064298716062506177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49994065547130245273905841307648 rfl
  have hInt80 : (-202029490073299064298716062506177 : Int) * 1099511627776 < ((-808097875020 : Int)+1) * 274884739034613334463221858304000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224890673487483089189316016996351 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P03AtanValue.lo))) = N3.frac (-808097875020) 1099511627776 := root129_rdn_cert (-808097875020 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (549769478069226668926443716608000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-808097875015 : Int)-1) * 549769478069226668926443716608000 < (-404058980144359985935017957810683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361774100763265248634748893396991 rfl
  have hInt84 : (-404058980144359985935017957810683 : Int) * 1099511627776 ≤ (-808097875015 : Int) * 549769478069226668926443716608000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187995377305961420291694823211008 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P03AtanValue.hi))) = N3.frac (-808097875015) 1099511627776 := root129_rup_cert (-808097875015 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082P03.g.lo = N3.frac (-202024468755) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-808097875020 : Int) * 274877906944 = (-202024468755 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P03AtanValue.lo))) = q11EdgeS000G006082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082P03.g.hi = N3.frac (-808097875015) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-808097875015 : Int) * 1099511627776 = (-808097875015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P03AtanValue.hi))) = q11EdgeS000G006082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082P03.l.lo = N3.frac (634840903341) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634840903341 : Int) * 1099511627776 = (634840903341 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.lo) = q11EdgeS000G006082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082P03.l.hi = N3.frac (1269681806687) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269681806687 : Int) * 2199023255552 = (1269681806687 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P03LogValue.hi) = q11EdgeS000G006082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082P03.a.lo = N3.frac (430015557015) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430015557015 : Int) * 274877906944 = (430015557015 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G006082P03AtanValue.lo = q11EdgeS000G006082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082P03.a.hi = N3.frac (860031114031) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (860031114031 : Int) * 549755813888 = (860031114031 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G006082P03AtanValue.hi = q11EdgeS000G006082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082P03_exact : edge (q11EdgeS000G006082X - pinnedEdge 3) q11EdgeS000G006082Y = q11EdgeS000G006082P03 := by
  rw [q11EdgeS000G006082P03U_exact]
  exact q11EdgeS000G006082P03AtU_exact

end Li2Lean.P0.Q11Data
end
