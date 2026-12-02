/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G001.Coordinates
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
def q11EdgeS004G001082F03U : Rat := ((30666770116759905380229 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082F03LogArgument : Rat := ((949333182327060929186768585060028981064092441 : Rat) / 28502332419199200701929519139095086025000000)
def q11EdgeS004G001082F03AtanArgument : Rat := ((10222256705586635126743 : Rat) / 993444788650000000000)
theorem q11EdgeS004G001082F03U_exact : q11EdgeS004G001082X + frequencyEdge 3 = q11EdgeS004G001082F03U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 2 + (7 : Int) * 5338757572619232605000) * (5338757572619232605000 : Int) = (30666770116759905380229 : Int) * 5338757572619232605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G001082X + frequencyEdge 3) = N3.frac (30666770116759905380229) (5338757572619232605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082F03U = N3.frac (30666770116759905380229) (5338757572619232605000) := rfl
  have hInt9 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30666770116759905380229 : Int) * 5338757572619232605000 = (30666770116759905380229 : Int) * 5338757572619232605000 := rfl
  have hBridge12 : (q11EdgeS004G001082X + frequencyEdge 3) = q11EdgeS004G001082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082F03LogArgument_exact : q11EdgeS004G001082F03U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082F03LogArgument := by
  have hBridge1 : q11EdgeS004G001082F03U = N3.frac (30666770116759905380229) (5338757572619232605000) := rfl
  have hInt2 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30666770116759905380229 : Int) * (30666770116759905380229 : Int) * (28502332419199200701929519139095086025000000 : Int) = (940450789394198340667366085060028981064092441 : Int) * 5338757572619232605000 * 5338757572619232605000 := rfl
  have hBridge6 : (q11EdgeS004G001082F03U * q11EdgeS004G001082F03U) = N3.frac (940450789394198340667366085060028981064092441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03U ^ 2) = (q11EdgeS004G001082F03U * q11EdgeS004G001082F03U) := pow_two q11EdgeS004G001082F03U
  have hBridge8 : (q11EdgeS004G001082F03U ^ 2) = N3.frac (940450789394198340667366085060028981064092441) (28502332419199200701929519139095086025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt10 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596066873190000000 : Int) * (596066873190000000 : Int) * (1140093296767968028077180765563803441 : Int) = (355295717314503540776100000000000000 : Int) * 1067751514523846521 * 1067751514523846521 := rfl
  have hBridge14 : (q11EdgeS004G001082Y * q11EdgeS004G001082Y) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G001082Y ^ 2) = (q11EdgeS004G001082Y * q11EdgeS004G001082Y) := pow_two q11EdgeS004G001082Y
  have hBridge16 : (q11EdgeS004G001082Y ^ 2) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := hBridge15.trans hBridge14
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((940450789394198340667366085060028981064092441 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 28502332419199200701929519139095086025000000) * (28502332419199200701929519139095086025000000 : Int) = (949333182327060929186768585060028981064092441 : Int) * 28502332419199200701929519139095086025000000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082F03U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (949333182327060929186768585060028981064092441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082F03LogArgument = N3.frac (949333182327060929186768585060028981064092441) (28502332419199200701929519139095086025000000) := rfl
  have hInt23 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (949333182327060929186768585060028981064092441 : Int) * 28502332419199200701929519139095086025000000 = (949333182327060929186768585060028981064092441 : Int) * 28502332419199200701929519139095086025000000 := rfl
  have hBridge26 : ((q11EdgeS004G001082F03U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082F03AtanArgument_exact : q11EdgeS004G001082F03U / q11EdgeS004G001082Y = q11EdgeS004G001082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G001082F03U = N3.frac (30666770116759905380229) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30666770116759905380229 : Int) * 1067751514523846521 * (993444788650000000000 : Int) = (10222256705586635126743 : Int) * 5338757572619232605000 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082F03U / q11EdgeS004G001082Y) = N3.frac (10222256705586635126743) (993444788650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082F03AtanArgument = N3.frac (10222256705586635126743) (993444788650000000000) := rfl
  have hInt10 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10222256705586635126743 : Int) * 993444788650000000000 = (10222256705586635126743 : Int) * 993444788650000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082F03U / q11EdgeS004G001082Y) = q11EdgeS004G001082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082F03LogK : Int := 5
def q11EdgeS004G001082F03LogDown : Rat := ((1144427034569 : Rat) / 1099511627776)
def q11EdgeS004G001082F03LogUp : Rat := ((572213517285 : Rat) / 549755813888)
def q11EdgeS004G001082F03LogY : Rat := ((44915406793 : Rat) / 2243938662345)
theorem q11EdgeS004G001082F03LogK_exact : logRed q11EdgeS004G001082F03LogArgument = q11EdgeS004G001082F03LogK := by
  have hBridge1 : q11EdgeS004G001082F03LogArgument = N3.frac (949333182327060929186768585060028981064092441) (28502332419199200701929519139095086025000000) := rfl
  have hInt2 : (28502332419199200701929519139095086025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10700163507977995870440983303613691836162839 : Int) * 949333182327060929186768585060028981064092441 + (356392597105708641041735567221061852648769817 : Int) * 28502332419199200701929519139095086025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082F03LogArgument.num = (949333182327060929186768585060028981064092441 : Int) ∧ q11EdgeS004G001082F03LogArgument.den = (28502332419199200701929519139095086025000000 : Nat) := N3.canonical hInt2 (-10700163507977995870440983303613691836162839) (356392597105708641041735567221061852648769817) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 949333182327060929186768585060028981064092441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (949333182327060929186768585060028981064092441 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 949333182327060929186768585060028981064092441 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28502332419199200701929519139095086025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28502332419199200701929519139095086025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28502332419199200701929519139095086025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (912074637414374422461744612451042752800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (949333182327060929186768585060028981064092441 : Int) * 1 * (912074637414374422461744612451042752800000000 : Int) = (949333182327060929186768585060028981064092441 : Int) * 28502332419199200701929519139095086025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082F03LogArgument / pow2z (5 : Int)) = N3.frac (949333182327060929186768585060028981064092441) (912074637414374422461744612451042752800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (912074637414374422461744612451042752800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 912074637414374422461744612451042752799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (949333182327060929186768585060028981064092441 : Int) * 3 ≤ (4 : Int) * 912074637414374422461744612451042752800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800299002676314902286672694624084068007722677 rfl
  have hBridge42 : (q11EdgeS004G001082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (912074637414374422461744612451042752800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 912074637414374422461744612451042752799999999 rfl
  have hInt45 : (2 : Int) * 912074637414374422461744612451042752800000000 ≤ (949333182327060929186768585060028981064092441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1023850272152433942636816530278001437592277323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G001082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G001082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 949333182327060929186768585060028981064092441 : Int) - (Nat.log2 28502332419199200701929519139095086025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G001082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G001082F03LogDown_exact : rdn (q11EdgeS004G001082F03LogArgument / pow2z q11EdgeS004G001082F03LogK) = q11EdgeS004G001082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G001082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G001082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F03LogArgument = N3.frac (949333182327060929186768585060028981064092441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (912074637414374422461744612451042752800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (949333182327060929186768585060028981064092441 : Int) * 1 * (912074637414374422461744612451042752800000000 : Int) = (949333182327060929186768585060028981064092441 : Int) * 28502332419199200701929519139095086025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F03LogArgument / pow2z q11EdgeS004G001082F03LogK) = N3.frac (949333182327060929186768585060028981064092441) (912074637414374422461744612451042752800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (912074637414374422461744612451042752800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1144427034569 : Int) * 912074637414374422461744612451042752800000000 ≤ (949333182327060929186768585060028981064092441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468539911938583207213767364772438844847241216 rfl
  have hInt18 : (949333182327060929186768585060028981064092441 : Int) * 1099511627776 < ((1144427034569 : Int)+1) * 912074637414374422461744612451042752800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 443534725475791215247977247678603907952758783 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082F03LogArgument / pow2z q11EdgeS004G001082F03LogK)) = N3.frac (1144427034569) 1099511627776 := root129_rdn_cert (1144427034569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082F03LogDown = N3.frac (1144427034569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1144427034569 : Int) * 1099511627776 = (1144427034569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082F03LogArgument / pow2z q11EdgeS004G001082F03LogK)) = q11EdgeS004G001082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082F03LogUp_exact : rup (q11EdgeS004G001082F03LogArgument / pow2z q11EdgeS004G001082F03LogK) = q11EdgeS004G001082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G001082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G001082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F03LogArgument = N3.frac (949333182327060929186768585060028981064092441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (912074637414374422461744612451042752800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (949333182327060929186768585060028981064092441 : Int) * 1 * (912074637414374422461744612451042752800000000 : Int) = (949333182327060929186768585060028981064092441 : Int) * 28502332419199200701929519139095086025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F03LogArgument / pow2z q11EdgeS004G001082F03LogK) = N3.frac (949333182327060929186768585060028981064092441) (912074637414374422461744612451042752800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (912074637414374422461744612451042752800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1144427034570 : Int)-1) * 912074637414374422461744612451042752800000000 < (949333182327060929186768585060028981064092441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468539911938583207213767364772438844847241215 rfl
  have hInt18 : (949333182327060929186768585060028981064092441 : Int) * 1099511627776 ≤ (1144427034570 : Int) * 912074637414374422461744612451042752800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 443534725475791215247977247678603907952758784 rfl
  have hBridge19 : (rup (q11EdgeS004G001082F03LogArgument / pow2z q11EdgeS004G001082F03LogK)) = N3.frac (1144427034570) 1099511627776 := root129_rup_cert (1144427034570 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082F03LogUp = N3.frac (572213517285) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1144427034570 : Int) * 549755813888 = (572213517285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082F03LogArgument / pow2z q11EdgeS004G001082F03LogK)) = q11EdgeS004G001082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082F03LogY_exact : logCoordinate q11EdgeS004G001082F03LogDown = q11EdgeS004G001082F03LogY := by
  have hBridge1 : q11EdgeS004G001082F03LogDown = N3.frac (1144427034569) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1144427034569 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (44915406793 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082F03LogDown - (1 : Rat)) = N3.frac (44915406793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1144427034569 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2243938662345 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082F03LogDown + (1 : Rat)) = N3.frac (2243938662345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44915406793 : Int) * 1099511627776 * (2243938662345 : Int) = (44915406793 : Int) * 1099511627776 * (2243938662345 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082F03LogDown - (1 : Rat)) / (q11EdgeS004G001082F03LogDown + (1 : Rat))) = N3.frac (44915406793) (2243938662345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082F03LogDown = ((q11EdgeS004G001082F03LogDown - (1 : Rat)) / (q11EdgeS004G001082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082F03LogDown = N3.frac (44915406793) (2243938662345) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt23 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44915406793 : Int) * 2243938662345 = (44915406793 : Int) * 2243938662345 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082F03LogDown = q11EdgeS004G001082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082F03LogH0 : Rat := ((83087806700164243894284586997782703548049153335705871612003952437803455599759831196120597020735093874274084418522074768554356 : Rat) / 83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375)
def q11EdgeS004G001082F03LogH1 : Rat := ((5500985308247719809434048130202020874762200104968756665154569074757965534517274377207351871824209669 : Rat) / 16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375)
def q11EdgeS004G001082F03LogH2 : Rat := ((655525608266852864741521529739126051980228851170420041561093721554627505056 : Rat) / 3276690022857897692811578816588830285198274481232416345764605296754523109375)
def q11EdgeS004G001082F03LogH3 : Rat := ((92993097483842105138910184916259264744623932501469 : Rat) / 650748830066398026011979718013185283795348979399375)
def q11EdgeS004G001082F03LogH4 : Rat := ((2052074980294065672770108 : Rat) / 18462622641344449043296425)
def q11EdgeS004G001082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082F03LogP1 : Rat := ((2017393767380670544849 : Rat) / 5035260720366667920899025)
def q11EdgeS004G001082F03LogP2 : Rat := ((4069877612666375058062643176081634520432801 : Rat) / 25353850522067455558908300701812413654364245950625)
def q11EdgeS004G001082F03LogP3 : Rat := ((8210545729795267820902295815986663352905234537547008179961192049 : Rat) / 127663247643814195823827746100863517605127577190873364120698907665760640625)
def q11EdgeS004G001082F03LogP4 : Rat := ((16563903782082952404452758829766427502344957680788438570223875293358245403968356705601 : Rat) / 642817736295340188798882593249986891779735835660456926829379348205875666259786594780046709937890625)
def q11EdgeS004G001082F03LogP5 : Rat := ((33415916253467264735252587965042571226496477105827284882725620141833309931853072871987395842843315359999249 : Rat) / 3236754897922945414580827609775607928719488902310184323309246551265011224662119687125403739526581531726651178058162119140625)
def q11EdgeS004G001082F03LogP6 : Rat := ((67413061181059307062273414583450423480277593915024468026198319214541678297062678721239753586308159169833648492709427697060818401 : Rat) / 16297904798965830821624098816137672350500324736115987556509026563423999740882876947795774008500492102630989985894499751485437737351824355410400390625)
theorem q11EdgeS004G001082F03LogH6_exact : hsum (q11EdgeS004G001082F03LogY ^ 2) 6 0 = q11EdgeS004G001082F03LogH6 := by
  have hBridge1 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt2 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge6 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge8 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082F03LogH5_exact : hsum (q11EdgeS004G001082F03LogY ^ 2) 5 1 = q11EdgeS004G001082F03LogH5 := by
  have hBridge1 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt2 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge6 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge8 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2017393767380670544849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5035260720366667920899025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH6)) = q11EdgeS004G001082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F03LogY ^ 2) 5 0 q11EdgeS004G001082F03LogH6 q11EdgeS004G001082F03LogH5 q11EdgeS004G001082F03LogH6_exact hBridge32
theorem q11EdgeS004G001082F03LogH4_exact : hsum (q11EdgeS004G001082F03LogY ^ 2) 4 2 = q11EdgeS004G001082F03LogH4 := by
  have hBridge1 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt2 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge6 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge8 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F03LogH4 = N3.frac (2052074980294065672770108) (18462622641344449043296425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55387867924033347129889275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2017393767380670544849 : Int) * (1 : Int) * (55387867924033347129889275 : Int) = (2017393767380670544849 : Int) * 5035260720366667920899025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH5) = N3.frac (2017393767380670544849) (55387867924033347129889275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55387867924033347129889275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18462622641344449043296425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55387867924033347129889275 + (2017393767380670544849 : Int) * 9) * (18462622641344449043296425 : Int) = (2052074980294065672770108 : Int) * 9 * 55387867924033347129889275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH5)) = N3.frac (2052074980294065672770108) (18462622641344449043296425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18462622641344449043296425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18462622641344449043296425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2052074980294065672770108 : Int) * 18462622641344449043296425 = (2052074980294065672770108 : Int) * 18462622641344449043296425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH5)) = q11EdgeS004G001082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F03LogY ^ 2) 4 1 q11EdgeS004G001082F03LogH5 q11EdgeS004G001082F03LogH4 q11EdgeS004G001082F03LogH5_exact hBridge32
theorem q11EdgeS004G001082F03LogH3_exact : hsum (q11EdgeS004G001082F03LogY ^ 2) 3 3 = q11EdgeS004G001082F03LogH3 := by
  have hBridge1 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt2 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge6 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge8 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F03LogH3 = N3.frac (92993097483842105138910184916259264744623932501469) (650748830066398026011979718013185283795348979399375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F03LogH4 = N3.frac (2052074980294065672770108) (18462622641344449043296425) := rfl
  have hInt19 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18462622641344449043296425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92964118580914003715997102573312183399335568485625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2017393767380670544849 : Int) * (2052074980294065672770108 : Int) * (92964118580914003715997102573312183399335568485625 : Int) = (4139843275443060416154620421011620755480573692 : Int) * 5035260720366667920899025 * 18462622641344449043296425 := rfl
  have hBridge23 : ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH4) = N3.frac (4139843275443060416154620421011620755480573692) (92964118580914003715997102573312183399335568485625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92964118580914003715997102573312183399335568485625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650748830066398026011979718013185283795348979399375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92964118580914003715997102573312183399335568485625 + (4139843275443060416154620421011620755480573692 : Int) * 7) * (650748830066398026011979718013185283795348979399375 : Int) = (92993097483842105138910184916259264744623932501469 : Int) * 7 * 92964118580914003715997102573312183399335568485625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH4)) = N3.frac (92993097483842105138910184916259264744623932501469) (650748830066398026011979718013185283795348979399375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650748830066398026011979718013185283795348979399375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650748830066398026011979718013185283795348979399375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92993097483842105138910184916259264744623932501469 : Int) * 650748830066398026011979718013185283795348979399375 = (92993097483842105138910184916259264744623932501469 : Int) * 650748830066398026011979718013185283795348979399375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH4)) = q11EdgeS004G001082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F03LogY ^ 2) 3 2 q11EdgeS004G001082F03LogH4 q11EdgeS004G001082F03LogH3 q11EdgeS004G001082F03LogH4_exact hBridge32
theorem q11EdgeS004G001082F03LogH2_exact : hsum (q11EdgeS004G001082F03LogY ^ 2) 2 4 = q11EdgeS004G001082F03LogH2 := by
  have hBridge1 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt2 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge6 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge8 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F03LogH2 = N3.frac (655525608266852864741521529739126051980228851170420041561093721554627505056) (3276690022857897692811578816588830285198274481232416345764605296754523109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F03LogH3 = N3.frac (92993097483842105138910184916259264744623932501469) (650748830066398026011979718013185283795348979399375) := rfl
  have hInt19 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650748830066398026011979718013185283795348979399375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3276690022857897692811578816588830285198274481232416345764605296754523109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2017393767380670544849 : Int) * (92993097483842105138910184916259264744623932501469 : Int) * (3276690022857897692811578816588830285198274481232416345764605296754523109375 : Int) = (187603695273326179205766421359994940573954923936772408172662203722883181 : Int) * 5035260720366667920899025 * 650748830066398026011979718013185283795348979399375 := rfl
  have hBridge23 : ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH3) = N3.frac (187603695273326179205766421359994940573954923936772408172662203722883181) (3276690022857897692811578816588830285198274481232416345764605296754523109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3276690022857897692811578816588830285198274481232416345764605296754523109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3276690022857897692811578816588830285198274481232416345764605296754523109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3276690022857897692811578816588830285198274481232416345764605296754523109375 + (187603695273326179205766421359994940573954923936772408172662203722883181 : Int) * 5) * (3276690022857897692811578816588830285198274481232416345764605296754523109375 : Int) = (655525608266852864741521529739126051980228851170420041561093721554627505056 : Int) * 5 * 3276690022857897692811578816588830285198274481232416345764605296754523109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH3)) = N3.frac (655525608266852864741521529739126051980228851170420041561093721554627505056) (3276690022857897692811578816588830285198274481232416345764605296754523109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3276690022857897692811578816588830285198274481232416345764605296754523109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3276690022857897692811578816588830285198274481232416345764605296754523109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (655525608266852864741521529739126051980228851170420041561093721554627505056 : Int) * 3276690022857897692811578816588830285198274481232416345764605296754523109375 = (655525608266852864741521529739126051980228851170420041561093721554627505056 : Int) * 3276690022857897692811578816588830285198274481232416345764605296754523109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH3)) = q11EdgeS004G001082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F03LogY ^ 2) 2 3 q11EdgeS004G001082F03LogH3 q11EdgeS004G001082F03LogH2 q11EdgeS004G001082F03LogH3_exact hBridge32
theorem q11EdgeS004G001082F03LogH1_exact : hsum (q11EdgeS004G001082F03LogY ^ 2) 1 5 = q11EdgeS004G001082F03LogH1 := by
  have hBridge1 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt2 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge6 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge8 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F03LogH1 = N3.frac (5500985308247719809434048130202020874762200104968756665154569074757965534517274377207351871824209669) (16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F03LogH2 = N3.frac (655525608266852864741521529739126051980228851170420041561093721554627505056) (3276690022857897692811578816588830285198274481232416345764605296754523109375) := rfl
  have hInt19 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3276690022857897692811578816588830285198274481232416345764605296754523109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2017393767380670544849 : Int) * (655525608266852864741521529739126051980228851170420041561093721554627505056 : Int) * (16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 : Int) = (1322453276475971932497054618799689535571288762625180058767984552140389850211288533618909022256544 : Int) * 5035260720366667920899025 * 3276690022857897692811578816588830285198274481232416345764605296754523109375 := rfl
  have hBridge23 : ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH2) = N3.frac (1322453276475971932497054618799689535571288762625180058767984552140389850211288533618909022256544) (16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 + (1322453276475971932497054618799689535571288762625180058767984552140389850211288533618909022256544 : Int) * 3) * (16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 : Int) = (5500985308247719809434048130202020874762200104968756665154569074757965534517274377207351871824209669 : Int) * 3 * 16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH2)) = N3.frac (5500985308247719809434048130202020874762200104968756665154569074757965534517274377207351871824209669) (16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5500985308247719809434048130202020874762200104968756665154569074757965534517274377207351871824209669 : Int) * 16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 = (5500985308247719809434048130202020874762200104968756665154569074757965534517274377207351871824209669 : Int) * 16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH2)) = q11EdgeS004G001082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F03LogY ^ 2) 1 4 q11EdgeS004G001082F03LogH2 q11EdgeS004G001082F03LogH1 q11EdgeS004G001082F03LogH2_exact hBridge32
theorem q11EdgeS004G001082F03LogH0_exact : hsum (q11EdgeS004G001082F03LogY ^ 2) 0 6 = q11EdgeS004G001082F03LogH0 := by
  have hBridge1 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt2 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge6 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge8 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F03LogH0 = N3.frac (83087806700164243894284586997782703548049153335705871612003952437803455599759831196120597020735093874274084418522074768554356) (83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F03LogH1 = N3.frac (5500985308247719809434048130202020874762200104968756665154569074757965534517274377207351871824209669) (16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375) := rfl
  have hInt19 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2017393767380670544849 : Int) * (5500985308247719809434048130202020874762200104968756665154569074757965534517274377207351871824209669 : Int) * (83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 : Int) = (11097653475311586710011680208766710915604843077807313733290955334834166765425893235234372886167893290037515029247043944981 : Int) * 5035260720366667920899025 * 16498988564913731512504653226749663555679886448618394455287403270617475434001189266021198888405859375 := rfl
  have hBridge23 : ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH1) = N3.frac (11097653475311586710011680208766710915604843077807313733290955334834166765425893235234372886167893290037515029247043944981) (83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 + (11097653475311586710011680208766710915604843077807313733290955334834166765425893235234372886167893290037515029247043944981 : Int) * 1) * (83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 : Int) = (83087806700164243894284586997782703548049153335705871612003952437803455599759831196120597020735093874274084418522074768554356 : Int) * 1 * 83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH1)) = N3.frac (83087806700164243894284586997782703548049153335705871612003952437803455599759831196120597020735093874274084418522074768554356) (83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83087806700164243894284586997782703548049153335705871612003952437803455599759831196120597020735093874274084418522074768554356 : Int) * 83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 = (83087806700164243894284586997782703548049153335705871612003952437803455599759831196120597020735093874274084418522074768554356 : Int) * 83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082F03LogY ^ 2) * q11EdgeS004G001082F03LogH1)) = q11EdgeS004G001082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F03LogY ^ 2) 0 5 q11EdgeS004G001082F03LogH1 q11EdgeS004G001082F03LogH0 q11EdgeS004G001082F03LogH1_exact hBridge32
theorem q11EdgeS004G001082F03LogP0_exact : (q11EdgeS004G001082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082F03LogP0 := by
  have hBridge1 : q11EdgeS004G001082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082F03LogP1_exact : (q11EdgeS004G001082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082F03LogP1 := by
  have hBridge1 : q11EdgeS004G001082F03LogP1 = N3.frac (2017393767380670544849) (5035260720366667920899025) := rfl
  have hBridge2 : q11EdgeS004G001082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt4 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge8 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge10 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2017393767380670544849 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 1 * 5035260720366667920899025 := rfl
  have hBridge15 : (q11EdgeS004G001082F03LogP0 * (q11EdgeS004G001082F03LogY ^ 2)) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2017393767380670544849 : Int) * 5035260720366667920899025 = (2017393767380670544849 : Int) * 5035260720366667920899025 := rfl
  have hBridge19 : (q11EdgeS004G001082F03LogP0 * (q11EdgeS004G001082F03LogY ^ 2)) = q11EdgeS004G001082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F03LogY ^ 2) 0 q11EdgeS004G001082F03LogP0 q11EdgeS004G001082F03LogP1 q11EdgeS004G001082F03LogP0_exact hBridge19
theorem q11EdgeS004G001082F03LogP2_exact : (q11EdgeS004G001082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082F03LogP2 := by
  have hBridge1 : q11EdgeS004G001082F03LogP2 = N3.frac (4069877612666375058062643176081634520432801) (25353850522067455558908300701812413654364245950625) := rfl
  have hBridge2 : q11EdgeS004G001082F03LogP1 = N3.frac (2017393767380670544849) (5035260720366667920899025) := rfl
  have hBridge3 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt4 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge8 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge10 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge9.trans hBridge8
  have hInt11 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25353850522067455558908300701812413654364245950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2017393767380670544849 : Int) * (2017393767380670544849 : Int) * (25353850522067455558908300701812413654364245950625 : Int) = (4069877612666375058062643176081634520432801 : Int) * 5035260720366667920899025 * 5035260720366667920899025 := rfl
  have hBridge15 : (q11EdgeS004G001082F03LogP1 * (q11EdgeS004G001082F03LogY ^ 2)) = N3.frac (4069877612666375058062643176081634520432801) (25353850522067455558908300701812413654364245950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25353850522067455558908300701812413654364245950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25353850522067455558908300701812413654364245950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4069877612666375058062643176081634520432801 : Int) * 25353850522067455558908300701812413654364245950625 = (4069877612666375058062643176081634520432801 : Int) * 25353850522067455558908300701812413654364245950625 := rfl
  have hBridge19 : (q11EdgeS004G001082F03LogP1 * (q11EdgeS004G001082F03LogY ^ 2)) = q11EdgeS004G001082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F03LogY ^ 2) 1 q11EdgeS004G001082F03LogP1 q11EdgeS004G001082F03LogP2 q11EdgeS004G001082F03LogP1_exact hBridge19
theorem q11EdgeS004G001082F03LogP3_exact : (q11EdgeS004G001082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082F03LogP3 := by
  have hBridge1 : q11EdgeS004G001082F03LogP3 = N3.frac (8210545729795267820902295815986663352905234537547008179961192049) (127663247643814195823827746100863517605127577190873364120698907665760640625) := rfl
  have hBridge2 : q11EdgeS004G001082F03LogP2 = N3.frac (4069877612666375058062643176081634520432801) (25353850522067455558908300701812413654364245950625) := rfl
  have hBridge3 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt4 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge8 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge10 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge9.trans hBridge8
  have hInt11 : (25353850522067455558908300701812413654364245950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127663247643814195823827746100863517605127577190873364120698907665760640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4069877612666375058062643176081634520432801 : Int) * (2017393767380670544849 : Int) * (127663247643814195823827746100863517605127577190873364120698907665760640625 : Int) = (8210545729795267820902295815986663352905234537547008179961192049 : Int) * 25353850522067455558908300701812413654364245950625 * 5035260720366667920899025 := rfl
  have hBridge15 : (q11EdgeS004G001082F03LogP2 * (q11EdgeS004G001082F03LogY ^ 2)) = N3.frac (8210545729795267820902295815986663352905234537547008179961192049) (127663247643814195823827746100863517605127577190873364120698907665760640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127663247643814195823827746100863517605127577190873364120698907665760640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127663247643814195823827746100863517605127577190873364120698907665760640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8210545729795267820902295815986663352905234537547008179961192049 : Int) * 127663247643814195823827746100863517605127577190873364120698907665760640625 = (8210545729795267820902295815986663352905234537547008179961192049 : Int) * 127663247643814195823827746100863517605127577190873364120698907665760640625 := rfl
  have hBridge19 : (q11EdgeS004G001082F03LogP2 * (q11EdgeS004G001082F03LogY ^ 2)) = q11EdgeS004G001082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F03LogY ^ 2) 2 q11EdgeS004G001082F03LogP2 q11EdgeS004G001082F03LogP3 q11EdgeS004G001082F03LogP2_exact hBridge19
theorem q11EdgeS004G001082F03LogP4_exact : (q11EdgeS004G001082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082F03LogP4 := by
  have hBridge1 : q11EdgeS004G001082F03LogP4 = N3.frac (16563903782082952404452758829766427502344957680788438570223875293358245403968356705601) (642817736295340188798882593249986891779735835660456926829379348205875666259786594780046709937890625) := rfl
  have hBridge2 : q11EdgeS004G001082F03LogP3 = N3.frac (8210545729795267820902295815986663352905234537547008179961192049) (127663247643814195823827746100863517605127577190873364120698907665760640625) := rfl
  have hBridge3 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt4 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge8 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge10 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge9.trans hBridge8
  have hInt11 : (127663247643814195823827746100863517605127577190873364120698907665760640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (642817736295340188798882593249986891779735835660456926829379348205875666259786594780046709937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8210545729795267820902295815986663352905234537547008179961192049 : Int) * (2017393767380670544849 : Int) * (642817736295340188798882593249986891779735835660456926829379348205875666259786594780046709937890625 : Int) = (16563903782082952404452758829766427502344957680788438570223875293358245403968356705601 : Int) * 127663247643814195823827746100863517605127577190873364120698907665760640625 * 5035260720366667920899025 := rfl
  have hBridge15 : (q11EdgeS004G001082F03LogP3 * (q11EdgeS004G001082F03LogY ^ 2)) = N3.frac (16563903782082952404452758829766427502344957680788438570223875293358245403968356705601) (642817736295340188798882593249986891779735835660456926829379348205875666259786594780046709937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (642817736295340188798882593249986891779735835660456926829379348205875666259786594780046709937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (642817736295340188798882593249986891779735835660456926829379348205875666259786594780046709937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16563903782082952404452758829766427502344957680788438570223875293358245403968356705601 : Int) * 642817736295340188798882593249986891779735835660456926829379348205875666259786594780046709937890625 = (16563903782082952404452758829766427502344957680788438570223875293358245403968356705601 : Int) * 642817736295340188798882593249986891779735835660456926829379348205875666259786594780046709937890625 := rfl
  have hBridge19 : (q11EdgeS004G001082F03LogP3 * (q11EdgeS004G001082F03LogY ^ 2)) = q11EdgeS004G001082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F03LogY ^ 2) 3 q11EdgeS004G001082F03LogP3 q11EdgeS004G001082F03LogP4 q11EdgeS004G001082F03LogP3_exact hBridge19
theorem q11EdgeS004G001082F03LogP5_exact : (q11EdgeS004G001082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082F03LogP5 := by
  have hBridge1 : q11EdgeS004G001082F03LogP5 = N3.frac (33415916253467264735252587965042571226496477105827284882725620141833309931853072871987395842843315359999249) (3236754897922945414580827609775607928719488902310184323309246551265011224662119687125403739526581531726651178058162119140625) := rfl
  have hBridge2 : q11EdgeS004G001082F03LogP4 = N3.frac (16563903782082952404452758829766427502344957680788438570223875293358245403968356705601) (642817736295340188798882593249986891779735835660456926829379348205875666259786594780046709937890625) := rfl
  have hBridge3 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt4 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge8 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge10 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge9.trans hBridge8
  have hInt11 : (642817736295340188798882593249986891779735835660456926829379348205875666259786594780046709937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3236754897922945414580827609775607928719488902310184323309246551265011224662119687125403739526581531726651178058162119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16563903782082952404452758829766427502344957680788438570223875293358245403968356705601 : Int) * (2017393767380670544849 : Int) * (3236754897922945414580827609775607928719488902310184323309246551265011224662119687125403739526581531726651178058162119140625 : Int) = (33415916253467264735252587965042571226496477105827284882725620141833309931853072871987395842843315359999249 : Int) * 642817736295340188798882593249986891779735835660456926829379348205875666259786594780046709937890625 * 5035260720366667920899025 := rfl
  have hBridge15 : (q11EdgeS004G001082F03LogP4 * (q11EdgeS004G001082F03LogY ^ 2)) = N3.frac (33415916253467264735252587965042571226496477105827284882725620141833309931853072871987395842843315359999249) (3236754897922945414580827609775607928719488902310184323309246551265011224662119687125403739526581531726651178058162119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3236754897922945414580827609775607928719488902310184323309246551265011224662119687125403739526581531726651178058162119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3236754897922945414580827609775607928719488902310184323309246551265011224662119687125403739526581531726651178058162119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33415916253467264735252587965042571226496477105827284882725620141833309931853072871987395842843315359999249 : Int) * 3236754897922945414580827609775607928719488902310184323309246551265011224662119687125403739526581531726651178058162119140625 = (33415916253467264735252587965042571226496477105827284882725620141833309931853072871987395842843315359999249 : Int) * 3236754897922945414580827609775607928719488902310184323309246551265011224662119687125403739526581531726651178058162119140625 := rfl
  have hBridge19 : (q11EdgeS004G001082F03LogP4 * (q11EdgeS004G001082F03LogY ^ 2)) = q11EdgeS004G001082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F03LogY ^ 2) 4 q11EdgeS004G001082F03LogP4 q11EdgeS004G001082F03LogP5 q11EdgeS004G001082F03LogP4_exact hBridge19
theorem q11EdgeS004G001082F03LogP6_exact : (q11EdgeS004G001082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082F03LogP6 := by
  have hBridge1 : q11EdgeS004G001082F03LogP6 = N3.frac (67413061181059307062273414583450423480277593915024468026198319214541678297062678721239753586308159169833648492709427697060818401) (16297904798965830821624098816137672350500324736115987556509026563423999740882876947795774008500492102630989985894499751485437737351824355410400390625) := rfl
  have hBridge2 : q11EdgeS004G001082F03LogP5 = N3.frac (33415916253467264735252587965042571226496477105827284882725620141833309931853072871987395842843315359999249) (3236754897922945414580827609775607928719488902310184323309246551265011224662119687125403739526581531726651178058162119140625) := rfl
  have hBridge3 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hInt4 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge8 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge10 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge9.trans hBridge8
  have hInt11 : (3236754897922945414580827609775607928719488902310184323309246551265011224662119687125403739526581531726651178058162119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16297904798965830821624098816137672350500324736115987556509026563423999740882876947795774008500492102630989985894499751485437737351824355410400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33415916253467264735252587965042571226496477105827284882725620141833309931853072871987395842843315359999249 : Int) * (2017393767380670544849 : Int) * (16297904798965830821624098816137672350500324736115987556509026563423999740882876947795774008500492102630989985894499751485437737351824355410400390625 : Int) = (67413061181059307062273414583450423480277593915024468026198319214541678297062678721239753586308159169833648492709427697060818401 : Int) * 3236754897922945414580827609775607928719488902310184323309246551265011224662119687125403739526581531726651178058162119140625 * 5035260720366667920899025 := rfl
  have hBridge15 : (q11EdgeS004G001082F03LogP5 * (q11EdgeS004G001082F03LogY ^ 2)) = N3.frac (67413061181059307062273414583450423480277593915024468026198319214541678297062678721239753586308159169833648492709427697060818401) (16297904798965830821624098816137672350500324736115987556509026563423999740882876947795774008500492102630989985894499751485437737351824355410400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16297904798965830821624098816137672350500324736115987556509026563423999740882876947795774008500492102630989985894499751485437737351824355410400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16297904798965830821624098816137672350500324736115987556509026563423999740882876947795774008500492102630989985894499751485437737351824355410400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67413061181059307062273414583450423480277593915024468026198319214541678297062678721239753586308159169833648492709427697060818401 : Int) * 16297904798965830821624098816137672350500324736115987556509026563423999740882876947795774008500492102630989985894499751485437737351824355410400390625 = (67413061181059307062273414583450423480277593915024468026198319214541678297062678721239753586308159169833648492709427697060818401 : Int) * 16297904798965830821624098816137672350500324736115987556509026563423999740882876947795774008500492102630989985894499751485437737351824355410400390625 := rfl
  have hBridge19 : (q11EdgeS004G001082F03LogP5 * (q11EdgeS004G001082F03LogY ^ 2)) = q11EdgeS004G001082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F03LogY ^ 2) 5 q11EdgeS004G001082F03LogP5 q11EdgeS004G001082F03LogP6 q11EdgeS004G001082F03LogP5_exact hBridge19
def q11EdgeS004G001082F03LogPositive : QI := ⟨((963659792291 : Rat) / 274877906944), ((1927319584583 : Rat) / 549755813888)⟩
theorem q11EdgeS004G001082F03LogPositive_exact : logPos q11EdgeS004G001082F03LogArgument q11EdgeS004G001082F03LogK = q11EdgeS004G001082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082F03LogArgument q11EdgeS004G001082F03LogK q11EdgeS004G001082F03LogDown q11EdgeS004G001082F03LogUp q11EdgeS004G001082F03LogY q11EdgeS004G001082F03LogH0 q11EdgeS004G001082F03LogP6 q11EdgeS004G001082F03LogPositive
    q11EdgeS004G001082F03LogDown_exact q11EdgeS004G001082F03LogUp_exact q11EdgeS004G001082F03LogY_exact q11EdgeS004G001082F03LogH0_exact q11EdgeS004G001082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F03LogDown = N3.frac (1144427034569) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082F03LogUp = N3.frac (572213517285) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082F03LogY = N3.frac (44915406793) (2243938662345) := rfl
  have hBridge7 : q11EdgeS004G001082F03LogH0 = N3.frac (83087806700164243894284586997782703548049153335705871612003952437803455599759831196120597020735093874274084418522074768554356) (83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375) := rfl
  have hBridge8 : q11EdgeS004G001082F03LogP6 = N3.frac (67413061181059307062273414583450423480277593915024468026198319214541678297062678721239753586308159169833648492709427697060818401) (16297904798965830821624098816137672350500324736115987556509026563423999740882876947795774008500492102630989985894499751485437737351824355410400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1144427034569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1144427034568 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2243938662345 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2243938662344 rfl
  have hInt15 : (0 : Int) * 2243938662345 ≤ (44915406793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44915406793 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G001082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44915406793 : Int) * (83087806700164243894284586997782703548049153335705871612003952437803455599759831196120597020735093874274084418522074768554356 : Int) * (186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375 : Int) = (3731922637476027994425058712715408718879952143632462115251788185667766239644326611274768378672340597254062899235541852079980224272140308 : Int) * 2243938662345 * 83076709046688932307574575317573936837133548492628064298270661482468621432994405302885362647848925980984046903492827724609375 := rfl
  have hBridge21 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogH0) = N3.frac (3731922637476027994425058712715408718879952143632462115251788185667766239644326611274768378672340597254062899235541852079980224272140308) (186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3731922637476027994425058712715408718879952143632462115251788185667766239644326611274768378672340597254062899235541852079980224272140308 : Int) * (186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375 : Int) = (7463845274952055988850117425430817437759904287264924230503576371335532479288653222549536757344681194508125798471083704159960448544280616 : Int) * 1 * 186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogH0)) = N3.frac (7463845274952055988850117425430817437759904287264924230503576371335532479288653222549536757344681194508125798471083704159960448544280616) (186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16297904798965830821624098816137672350500324736115987556509026563423999740882876947795774008500492102630989985894499751485437737351824355410400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (36571498693617542553236752597900066593543590679848224228321530164647722281626349507552085524878512908052020124091194190641168083100036186725005716039927978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44915406793 : Int) * (67413061181059307062273414583450423480277593915024468026198319214541678297062678721239753586308159169833648492709427697060818401 : Int) * (36571498693617542553236752597900066593543590679848224228321530164647722281626349507552085524878512908052020124091194190641168083100036186725005716039927978515625 : Int) = (3027885066108675803360708199404814416164786943256585455945119288814007721765509711782748581612111604168071496189415239759707828942414797993 : Int) * 2243938662345 * 16297904798965830821624098816137672350500324736115987556509026563423999740882876947795774008500492102630989985894499751485437737351824355410400390625 := rfl
  have hBridge31 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogP6) = N3.frac (3027885066108675803360708199404814416164786943256585455945119288814007721765509711782748581612111604168071496189415239759707828942414797993) (36571498693617542553236752597900066593543590679848224228321530164647722281626349507552085524878512908052020124091194190641168083100036186725005716039927978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2243938662345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44915406793 : Int) * (44915406793 : Int) * (5035260720366667920899025 : Int) = (2017393767380670544849 : Int) * 2243938662345 * 2243938662345 := rfl
  have hBridge36 : (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) = N3.frac (2017393767380670544849) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G001082F03LogY ^ 2) = (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogY) := pow_two q11EdgeS004G001082F03LogY
  have hBridge38 : (q11EdgeS004G001082F03LogY ^ 2) = N3.frac (2017393767380670544849) (5035260720366667920899025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5035260720366667920899025 - (2017393767380670544849 : Int) * 1) * (5035260720366667920899025 : Int) = (5033243326599287250354176 : Int) * 1 * 5035260720366667920899025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G001082F03LogY ^ 2)) = N3.frac (5033243326599287250354176) (5035260720366667920899025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (36571498693617542553236752597900066593543590679848224228321530164647722281626349507552085524878512908052020124091194190641168083100036186725005716039927978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5035260720366667920899025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36556846202391050160829236547437419506788426026808771357170817607847678533158800323782742622019219762311292250619479380481704426770104183981419056332800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5033243326599287250354176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3027885066108675803360708199404814416164786943256585455945119288814007721765509711782748581612111604168071496189415239759707828942414797993 : Int) * 5035260720366667920899025 * (36556846202391050160829236547437419506788426026808771357170817607847678533158800323782742622019219762311292250619479380481704426770104183981419056332800000000000 : Int) = (3027885066108675803360708199404814416164786943256585455945119288814007721765509711782748581612111604168071496189415239759707828942414797993 : Int) * 36571498693617542553236752597900066593543590679848224228321530164647722281626349507552085524878512908052020124091194190641168083100036186725005716039927978515625 * (5033243326599287250354176 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogP6) / ((1 : Rat) - (q11EdgeS004G001082F03LogY ^ 2))) = N3.frac (3027885066108675803360708199404814416164786943256585455945119288814007721765509711782748581612111604168071496189415239759707828942414797993) (36556846202391050160829236547437419506788426026808771357170817607847678533158800323782742622019219762311292250619479380481704426770104183981419056332800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36556846202391050160829236547437419506788426026808771357170817607847678533158800323782742622019219762311292250619479380481704426770104183981419056332800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18278423101195525080414618273718709753394213013404385678585408803923839266579400161891371311009609881155646125309739690240852213385052091990709528166400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3027885066108675803360708199404814416164786943256585455945119288814007721765509711782748581612111604168071496189415239759707828942414797993 : Int) * (18278423101195525080414618273718709753394213013404385678585408803923839266579400161891371311009609881155646125309739690240852213385052091990709528166400000000000 : Int) = (3027885066108675803360708199404814416164786943256585455945119288814007721765509711782748581612111604168071496189415239759707828942414797993 : Int) * 1 * 36556846202391050160829236547437419506788426026808771357170817607847678533158800323782742622019219762311292250619479380481704426770104183981419056332800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogP6) / ((1 : Rat) - (q11EdgeS004G001082F03LogY ^ 2)))) = N3.frac (3027885066108675803360708199404814416164786943256585455945119288814007721765509711782748581612111604168071496189415239759707828942414797993) (18278423101195525080414618273718709753394213013404385678585408803923839266579400161891371311009609881155646125309739690240852213385052091990709528166400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G001082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G001082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G001082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G001082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((572213517285 : Int) * 1099511627776 - (1144427034569 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G001082F03LogUp - q11EdgeS004G001082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1144427034569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1144427034569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1144427034569 : Int) = (1 : Int) * 1099511627776 * (1144427034569 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G001082F03LogUp - q11EdgeS004G001082F03LogDown) / q11EdgeS004G001082F03LogDown) = N3.frac (1) (1144427034569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (18278423101195525080414618273718709753394213013404385678585408803923839266579400161891371311009609881155646125309739690240852213385052091990709528166400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (201062654113150775884560801010905807287336343147448242464439496843162231932373401780805084421105708692712107378407136592649374347235573011897804809830400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7463845274952055988850117425430817437759904287264924230503576371335532479288653222549536757344681194508125798471083704159960448544280616 : Int) * 18278423101195525080414618273718709753394213013404385678585408803923839266579400161891371311009609881155646125309739690240852213385052091990709528166400000000000 - (3027885066108675803360708199404814416164786943256585455945119288814007721765509711782748581612111604168071496189415239759707828942414797993 : Int) * 186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375) * (201062654113150775884560801010905807287336343147448242464439496843162231932373401780805084421105708692712107378407136592649374347235573011897804809830400000000000 : Int) = (8050146304483298161628095476852390593155879170036160843099059425315405294493460504598451861980583540246485777104224488879089631637187352064342228470468822533309 : Int) * 186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375 * 18278423101195525080414618273718709753394213013404385678585408803923839266579400161891371311009609881155646125309739690240852213385052091990709528166400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogP6) / ((1 : Rat) - (q11EdgeS004G001082F03LogY ^ 2))))) = N3.frac (8050146304483298161628095476852390593155879170036160843099059425315405294493460504598451861980583540246485777104224488879089631637187352064342228470468822533309) (201062654113150775884560801010905807287336343147448242464439496843162231932373401780805084421105708692712107378407136592649374347235573011897804809830400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G001082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (201062654113150775884560801010905807287336343147448242464439496843162231932373401780805084421105708692712107378407136592649374347235573011897804809830400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (392700496314747609149532814474425404858078795209859848563358392271801234242916800353134930509972087290453334723451438657518309271944478538862900019200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((8050146304483298161628095476852390593155879170036160843099059425315405294493460504598451861980583540246485777104224488879089631637187352064342228470468822533309 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 201062654113150775884560801010905807287336343147448242464439496843162231932373401780805084421105708692712107378407136592649374347235573011897804809830400000000000) * (392700496314747609149532814474425404858078795209859848563358392271801234242916800353134930509972087290453334723451438657518309271944478538862900019200000000000000000000 : Int) = (1376719151126236434776488308457763742975320609874248317561030206867805635592280634105398975076965165799287337068620039626463411014161647519025621353075026751974765344657 : Int) * 201062654113150775884560801010905807287336343147448242464439496843162231932373401780805084421105708692712107378407136592649374347235573011897804809830400000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogP6) / ((1 : Rat) - (q11EdgeS004G001082F03LogY ^ 2))))) + ((q11EdgeS004G001082F03LogK : Rat) * L2.lo)) = N3.frac (1376719151126236434776488308457763742975320609874248317561030206867805635592280634105398975076965165799287337068620039626463411014161647519025621353075026751974765344657) (392700496314747609149532814474425404858078795209859848563358392271801234242916800353134930509972087290453334723451438657518309271944478538862900019200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (18278423101195525080414618273718709753394213013404385678585408803923839266579400161891371311009609881155646125309739690240852213385052091990709528166400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (40212530822630155176912160202181161457467268629489648492887899368632446386474680356161016884221141738542421475681427318529874869447114602379560961966080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7463845274952055988850117425430817437759904287264924230503576371335532479288653222549536757344681194508125798471083704159960448544280616 : Int) * 18278423101195525080414618273718709753394213013404385678585408803923839266579400161891371311009609881155646125309739690240852213385052091990709528166400000000000 + (3027885066108675803360708199404814416164786943256585455945119288814007721765509711782748581612111604168071496189415239759707828942414797993 : Int) * 186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375) * (40212530822630155176912160202181161457467268629489648492887899368632446386474680356161016884221141738542421475681427318529874869447114602379560961966080000000000 : Int) = (1610029260896659632338941789661356292165962950084613352050936947613410034904850625790472006371884950781141249179938188834157440910670897467811160141440389617831 : Int) * 186419039370251922913575146649448313396952974928671009695068119223728953046789662883225355228894346257414259115408435152661490975146484375 * 18278423101195525080414618273718709753394213013404385678585408803923839266579400161891371311009609881155646125309739690240852213385052091990709528166400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogP6) / ((1 : Rat) - (q11EdgeS004G001082F03LogY ^ 2))))) = N3.frac (1610029260896659632338941789661356292165962950084613352050936947613410034904850625790472006371884950781141249179938188834157440910670897467811160141440389617831) (40212530822630155176912160202181161457467268629489648492887899368632446386474680356161016884221141738542421475681427318529874869447114602379560961966080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (40212530822630155176912160202181161457467268629489648492887899368632446386474680356161016884221141738542421475681427318529874869447114602379560961966080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1144427034569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (40212530822630155176912160202181161457467268629489648492887899368632446386474680356161016884221141738542421475681427318529874869447114602379560961966080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1610029260896659632338941789661356292165962950084613352050936947613410034904850625790472006371884950781141249179938188834157440910670897467811160141440389617831 : Int) * 1144427034569 + (1 : Int) * 40212530822630155176912160202181161457467268629489648492887899368632446386474680356161016884221141738542421475681427318529874869447114602379560961966080000000000) * (40212530822630155176912160202181161457467268629489648492887899368632446386474680356161016884221141738542421475681427318529874869447114602379560961966080000000000 : Int) = (1610029260931797329726328747669453277662002863372978189794196738361216747790602350137174173845226447878185384446603261785369287946862401753661636357760389617831 : Int) * 40212530822630155176912160202181161457467268629489648492887899368632446386474680356161016884221141738542421475681427318529874869447114602379560961966080000000000 * 1144427034569 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogP6) / ((1 : Rat) - (q11EdgeS004G001082F03LogY ^ 2))))) + ((q11EdgeS004G001082F03LogUp - q11EdgeS004G001082F03LogDown) / q11EdgeS004G001082F03LogDown)) = N3.frac (1610029260931797329726328747669453277662002863372978189794196738361216747790602350137174173845226447878185384446603261785369287946862401753661636357760389617831) (40212530822630155176912160202181161457467268629489648492887899368632446386474680356161016884221141738542421475681427318529874869447114602379560961966080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G001082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (40212530822630155176912160202181161457467268629489648492887899368632446386474680356161016884221141738542421475681427318529874869447114602379560961966080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (392700496314747609149532814474425404858078795209859848563358392271801234242916800353134930509972087290453334723451438657518309271944478538862900019200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1610029260931797329726328747669453277662002863372978189794196738361216747790602350137174173845226447878185384446603261785369287946862401753661636357760389617831 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 40212530822630155176912160202181161457467268629489648492887899368632446386474680356161016884221141738542421475681427318529874869447114602379560961966080000000000) * (392700496314747609149532814474425404858078795209859848563358392271801234242916800353134930509972087290453334723451438657518309271944478538862900019200000000000000000000 : Int) = (1376719151126579576354630616137569660308478694155270308073351702926844541171932487094272471496706212104069498332749571586446452703593601307438146402009618530520341563503 : Int) * 40212530822630155176912160202181161457467268629489648492887899368632446386474680356161016884221141738542421475681427318529874869447114602379560961966080000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogP6) / ((1 : Rat) - (q11EdgeS004G001082F03LogY ^ 2))))) + ((q11EdgeS004G001082F03LogUp - q11EdgeS004G001082F03LogDown) / q11EdgeS004G001082F03LogDown)) + ((q11EdgeS004G001082F03LogK : Rat) * L2.hi)) = N3.frac (1376719151126579576354630616137569660308478694155270308073351702926844541171932487094272471496706212104069498332749571586446452703593601307438146402009618530520341563503) (392700496314747609149532814474425404858078795209859848563358392271801234242916800353134930509972087290453334723451438657518309271944478538862900019200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (392700496314747609149532814474425404858078795209859848563358392271801234242916800353134930509972087290453334723451438657518309271944478538862900019200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3854639169164 : Int) * 392700496314747609149532814474425404858078795209859848563358392271801234242916800353134930509972087290453334723451438657518309271944478538862900019200000000000000000000 ≤ (1376719151126236434776488308457763742975320609874248317561030206867805635592280634105398975076965165799287337068620039626463411014161647519025621353075026751974765344657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231998089224942140974905275190072657335556618811036776584280811388200000243398293050342959920217973744758766429520856160137561854095248056658639169720466579451734392832 rfl
  have hInt114 : (1376719151126236434776488308457763742975320609874248317561030206867805635592280634105398975076965165799287337068620039626463411014161647519025621353075026751974765344657 : Int) * 1099511627776 < ((3854639169164 : Int)+1) * 392700496314747609149532814474425404858078795209859848563358392271801234242916800353134930509972087290453334723451438657518309271944478538862900019200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160702407089805468174627539284352747522522176398823071979077580883601233999518507302791970589754113545694568293930582497380747417849230482204260849479533420548265607167 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogP6) / ((1 : Rat) - (q11EdgeS004G001082F03LogY ^ 2))))) + ((q11EdgeS004G001082F03LogK : Rat) * L2.lo))) = N3.frac (3854639169164) 1099511627776 := root129_rdn_cert (3854639169164 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (392700496314747609149532814474425404858078795209859848563358392271801234242916800353134930509972087290453334723451438657518309271944478538862900019200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3854639169166 : Int)-1) * 392700496314747609149532814474425404858078795209859848563358392271801234242916800353134930509972087290453334723451438657518309271944478538862900019200000000000000000000 < (1376719151126579576354630616137569660308478694155270308073351702926844541171932487094272471496706212104069498332749571586446452703593601307438146402009618530520341563503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216585748051068751021802431453185399037765236655413244530358491112976469171430357711193992382669831064700996740039278805615819267616073058242800133233888766692402659327 rfl
  have hInt118 : (1376719151126579576354630616137569660308478694155270308073351702926844541171932487094272471496706212104069498332749571586446452703593601307438146402009618530520341563503 : Int) * 1099511627776 ≤ (3854639169166 : Int) * 392700496314747609149532814474425404858078795209859848563358392271801234242916800353134930509972087290453334723451438657518309271944478538862900019200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176114748263678858127730383021240005820313558554446604032999901158824765071486442641940938127302256225752337983412159851902490004328405480620099885966111233307597340672 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogP6) / ((1 : Rat) - (q11EdgeS004G001082F03LogY ^ 2))))) + ((q11EdgeS004G001082F03LogUp - q11EdgeS004G001082F03LogDown) / q11EdgeS004G001082F03LogDown)) + ((q11EdgeS004G001082F03LogK : Rat) * L2.hi))) = N3.frac (3854639169166) 1099511627776 := root129_rup_cert (3854639169166 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G001082F03LogPositive.lo = N3.frac (963659792291) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G001082F03LogPositive.hi = N3.frac (1927319584583) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3854639169164 : Int) * 274877906944 = (963659792291 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogP6) / ((1 : Rat) - (q11EdgeS004G001082F03LogY ^ 2))))) + ((q11EdgeS004G001082F03LogK : Rat) * L2.lo))) = q11EdgeS004G001082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3854639169166 : Int) * 549755813888 = (1927319584583 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G001082F03LogY * q11EdgeS004G001082F03LogP6) / ((1 : Rat) - (q11EdgeS004G001082F03LogY ^ 2))))) + ((q11EdgeS004G001082F03LogUp - q11EdgeS004G001082F03LogDown) / q11EdgeS004G001082F03LogDown)) + ((q11EdgeS004G001082F03LogK : Rat) * L2.hi))) = q11EdgeS004G001082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G001082F03LogValue : QI := ⟨((963659792291 : Rat) / 274877906944), ((1927319584583 : Rat) / 549755813888)⟩
theorem q11EdgeS004G001082F03LogValue_exact : logI q11EdgeS004G001082F03LogArgument = q11EdgeS004G001082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082F03LogArgument q11EdgeS004G001082F03LogK q11EdgeS004G001082F03LogPositive q11EdgeS004G001082F03LogValue q11EdgeS004G001082F03LogK_exact q11EdgeS004G001082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F03LogArgument = N3.frac (949333182327060929186768585060028981064092441) (28502332419199200701929519139095086025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt7 : (0 : Int) * 28502332419199200701929519139095086025000000 < (949333182327060929186768585060028981064092441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 949333182327060929186768585060028981064092440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082F03LogPositive.lo = N3.frac (963659792291) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G001082F03LogPositive.hi = N3.frac (1927319584583) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G001082F03LogValue.lo = N3.frac (963659792291) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G001082F03LogValue.hi = N3.frac (1927319584583) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (963659792291 : Int) * 274877906944 = (963659792291 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G001082F03LogPositive.lo = q11EdgeS004G001082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1927319584583 : Int) * 549755813888 = (1927319584583 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G001082F03LogPositive.hi = q11EdgeS004G001082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082F03AtanMagnitude : Rat := ((10222256705586635126743 : Rat) / 993444788650000000000)
def q11EdgeS004G001082F03AtanReduced : Rat := ((993444788650000000000 : Rat) / 10222256705586635126743)
def q11EdgeS004G001082F03AtanRatio : Rat := ((993444788650000000000 : Rat) / 10222256705586635126743)
def q11EdgeS004G001082F03AtanDown : Rat := ((13356934385 : Rat) / 137438953472)
def q11EdgeS004G001082F03AtanUp : Rat := ((106855475081 : Rat) / 1099511627776)
def q11EdgeS004G001082F03AtanIndex : Nat := 0
theorem q11EdgeS004G001082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082F03AtanArgument = q11EdgeS004G001082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082F03AtanArgument = N3.frac (10222256705586635126743) (993444788650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt5 : (0 : Int) * 993444788650000000000 ≤ (10222256705586635126743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10222256705586635126743 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082F03AtanMagnitude = N3.frac (10222256705586635126743) (993444788650000000000) := rfl
  have hInt8 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10222256705586635126743 : Int) * 993444788650000000000 = (10222256705586635126743 : Int) * 993444788650000000000 := rfl
  have hBridge11 : q11EdgeS004G001082F03AtanArgument = q11EdgeS004G001082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082F03AtanMagnitude = q11EdgeS004G001082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G001082F03AtanMagnitude = N3.frac (10222256705586635126743) (993444788650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt5 : (1 : Int) * 993444788650000000000 < (10222256705586635126743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9228811916936635126742 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (993444788650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10222256705586635126743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10222256705586635126743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 993444788650000000000 * (10222256705586635126743 : Int) = (993444788650000000000 : Int) * 1 * (10222256705586635126743 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082F03AtanMagnitude) = N3.frac (993444788650000000000) (10222256705586635126743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082F03AtanReduced = N3.frac (993444788650000000000) (10222256705586635126743) := rfl
  have hInt14 : (10222256705586635126743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10222256705586635126743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (993444788650000000000 : Int) * 10222256705586635126743 = (993444788650000000000 : Int) * 10222256705586635126743 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082F03AtanMagnitude) = q11EdgeS004G001082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082F03AtanIndex_exact : atIdx q11EdgeS004G001082F03AtanReduced = q11EdgeS004G001082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G001082F03AtanReduced = N3.frac (993444788650000000000) (10222256705586635126743) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10222256705586635126743 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10222256705586635126742 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (993444788650000000000 : Int) * 8 < (1 : Int) * 10222256705586635126743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2274698396386635126742 rfl
  have hBridge13 : q11EdgeS004G001082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G001082F03AtanIndex]
theorem q11EdgeS004G001082F03AtanRatio_exact : (q11EdgeS004G001082F03AtanReduced - (q11EdgeS004G001082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082F03AtanReduced * ((q11EdgeS004G001082F03AtanIndex : Rat) / 4)) = q11EdgeS004G001082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G001082F03AtanReduced = N3.frac (993444788650000000000) (10222256705586635126743) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G001082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G001082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G001082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10222256705586635126743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10222256705586635126743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((993444788650000000000 : Int) * 1 - (0 : Int) * 10222256705586635126743) * (10222256705586635126743 : Int) = (993444788650000000000 : Int) * 10222256705586635126743 * 1 := rfl
  have hBridge16 : (q11EdgeS004G001082F03AtanReduced - ((q11EdgeS004G001082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (993444788650000000000) (10222256705586635126743) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10222256705586635126743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (993444788650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10222256705586635126743 * 1 := rfl
  have hBridge22 : (q11EdgeS004G001082F03AtanReduced * ((q11EdgeS004G001082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082F03AtanReduced * ((q11EdgeS004G001082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10222256705586635126743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10222256705586635126743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (993444788650000000000 : Int) * 1 * (10222256705586635126743 : Int) = (993444788650000000000 : Int) * 10222256705586635126743 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082F03AtanReduced - ((q11EdgeS004G001082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082F03AtanReduced * ((q11EdgeS004G001082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (993444788650000000000) (10222256705586635126743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082F03AtanRatio = N3.frac (993444788650000000000) (10222256705586635126743) := rfl
  have hInt35 : (10222256705586635126743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10222256705586635126743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (993444788650000000000 : Int) * 10222256705586635126743 = (993444788650000000000 : Int) * 10222256705586635126743 := rfl
  have hBridge38 : ((q11EdgeS004G001082F03AtanReduced - ((q11EdgeS004G001082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082F03AtanReduced * ((q11EdgeS004G001082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082F03AtanDown_exact : rdn q11EdgeS004G001082F03AtanRatio = q11EdgeS004G001082F03AtanDown := by
  have hBridge1 : q11EdgeS004G001082F03AtanRatio = N3.frac (993444788650000000000) (10222256705586635126743) := rfl
  have hInt2 : 0 < (10222256705586635126743 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (106855475080 : Int) * 10222256705586635126743 ≤ (993444788650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8970202975660721935560 rfl
  have hInt4 : (993444788650000000000 : Int) * 1099511627776 < ((106855475080 : Int)+1) * 10222256705586635126743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252053729925913191182 rfl
  have hBridge5 : (rdn q11EdgeS004G001082F03AtanRatio) = N3.frac (106855475080) 1099511627776 := root129_rdn_cert (106855475080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106855475080 : Int) * 137438953472 = (13356934385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082F03AtanRatio) = q11EdgeS004G001082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082F03AtanUp_exact : rup q11EdgeS004G001082F03AtanRatio = q11EdgeS004G001082F03AtanUp := by
  have hBridge1 : q11EdgeS004G001082F03AtanRatio = N3.frac (993444788650000000000) (10222256705586635126743) := rfl
  have hInt2 : 0 < (10222256705586635126743 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((106855475081 : Int)-1) * 10222256705586635126743 < (993444788650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8970202975660721935559 rfl
  have hInt4 : (993444788650000000000 : Int) * 1099511627776 ≤ (106855475081 : Int) * 10222256705586635126743 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1252053729925913191183 rfl
  have hBridge5 : (rup q11EdgeS004G001082F03AtanRatio) = N3.frac (106855475081) 1099511627776 := root129_rup_cert (106855475081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082F03AtanUp = N3.frac (106855475081) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106855475081 : Int) * 1099511627776 = (106855475081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082F03AtanRatio) = q11EdgeS004G001082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082F03AtanH0 : Rat := ((1661383586646967541660098671802171277129895737472999237762215421118549495076455033522036742409177079555045211661857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS004G001082F03AtanH1 : Rat := ((29244161345832753097038614717712945785549045336778541892589368452534953520238350311603215551 : Rat) / (693 * 2 ^ 296))
def q11EdgeS004G001082F03AtanH2 : Rat := ((4639529741561822696501807965780727009358280245808453678039120236557797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G001082F03AtanH3 : Rat := ((35066893631159513329626327987924450867323131519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G001082F03AtanH4 : Rat := ((206178455980777631448599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G001082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082F03AtanP1 : Rat := ((178407696165195328225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G001082F03AtanP2 : Rat := ((31829306050972651824461535667365481650625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G001082F03AtanP3 : Rat := ((5678593163090942031276784817677066439676268372310211651390625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G001082F03AtanP4 : Rat := ((1013104723686484267702700241990762179320425798738988374503928517520693574562890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G001082F03AtanP5 : Rat := ((180745679726982451896772663751660666890946898122736668535476005390198265963538161785815227701650390625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G001082F03AtanP6 : Rat := ((32246420311903190163083635305619129760500463108296537364561088678909842380795735195955072774487720278283498653496337890625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G001082F03AtanH6_exact : hsum (-q11EdgeS004G001082F03AtanDown ^ 2) 6 0 = q11EdgeS004G001082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge8 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (-178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082F03AtanH5_exact : hsum (-q11EdgeS004G001082F03AtanDown ^ 2) 5 1 = q11EdgeS004G001082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge8 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (-178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-178407696165195328225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH6)) = q11EdgeS004G001082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F03AtanDown ^ 2) 5 0 q11EdgeS004G001082F03AtanH6 q11EdgeS004G001082F03AtanH5 q11EdgeS004G001082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_feaf514ed542a1a9 : q11EdgeS004G001082F03AtanH4 = N3.frac (206178455980777631448599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanH4_exact : hsum (-q11EdgeS004G001082F03AtanDown ^ 2) 4 2 = q11EdgeS004G001082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge8 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (-178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F03AtanH4 = N3.frac (206178455980777631448599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_feaf514ed542a1a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-178407696165195328225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-178407696165195328225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH5) = N3.frac (-178407696165195328225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-178407696165195328225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206178455980777631448599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH5)) = N3.frac (206178455980777631448599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206178455980777631448599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206178455980777631448599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH5)) = q11EdgeS004G001082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F03AtanDown ^ 2) 4 1 q11EdgeS004G001082F03AtanH5 q11EdgeS004G001082F03AtanH4 q11EdgeS004G001082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c7b86d5b5411f9e2 : q11EdgeS004G001082F03AtanH3 = N3.frac (35066893631159513329626327987924450867323131519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanH3_exact : hsum (-q11EdgeS004G001082F03AtanDown ^ 2) 3 3 = q11EdgeS004G001082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge8 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (-178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F03AtanH3 = N3.frac (35066893631159513329626327987924450867323131519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c7b86d5b5411f9e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F03AtanH4 = N3.frac (206178455980777631448599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_feaf514ed542a1a9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-178407696165195328225 : Int) * (206178455980777631448599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-36783823330427675223749965135793394021406775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH4) = N3.frac (-36783823330427675223749965135793394021406775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-36783823330427675223749965135793394021406775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35066893631159513329626327987924450867323131519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH4)) = N3.frac (35066893631159513329626327987924450867323131519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35066893631159513329626327987924450867323131519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35066893631159513329626327987924450867323131519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH4)) = q11EdgeS004G001082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F03AtanDown ^ 2) 3 2 q11EdgeS004G001082F03AtanH4 q11EdgeS004G001082F03AtanH3 q11EdgeS004G001082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eb2933b3a1b46ccf : q11EdgeS004G001082F03AtanH2 = N3.frac (4639529741561822696501807965780727009358280245808453678039120236557797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanH2_exact : hsum (-q11EdgeS004G001082F03AtanDown ^ 2) 2 4 = q11EdgeS004G001082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge8 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (-178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F03AtanH2 = N3.frac (4639529741561822696501807965780727009358280245808453678039120236557797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_eb2933b3a1b46ccf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F03AtanH3 = N3.frac (35066893631159513329626327987924450867323131519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c7b86d5b5411f9e2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-178407696165195328225 : Int) * (35066893631159513329626327987924450867323131519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-6256203704405129584850479609084800969871005079340100862416047823775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH3) = N3.frac (-6256203704405129584850479609084800969871005079340100862416047823775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-6256203704405129584850479609084800969871005079340100862416047823775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4639529741561822696501807965780727009358280245808453678039120236557797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH3)) = N3.frac (4639529741561822696501807965780727009358280245808453678039120236557797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4639529741561822696501807965780727009358280245808453678039120236557797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4639529741561822696501807965780727009358280245808453678039120236557797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH3)) = q11EdgeS004G001082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F03AtanDown ^ 2) 2 3 q11EdgeS004G001082F03AtanH3 q11EdgeS004G001082F03AtanH2 q11EdgeS004G001082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dd95289a5fd9f5fa : q11EdgeS004G001082F03AtanH1 = N3.frac (29244161345832753097038614717712945785549045336778541892589368452534953520238350311603215551) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanH1_exact : hsum (-q11EdgeS004G001082F03AtanDown ^ 2) 1 5 = q11EdgeS004G001082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge8 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (-178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F03AtanH1 = N3.frac (29244161345832753097038614717712945785549045336778541892589368452534953520238350311603215551) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_dd95289a5fd9f5fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F03AtanH2 = N3.frac (4639529741561822696501807965780727009358280245808453678039120236557797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_eb2933b3a1b46ccf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-178407696165195328225 : Int) * (4639529741561822696501807965780727009358280245808453678039120236557797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-165545562496389773462069908697451414631529596773412725969909285018926495094823383919584065 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH2) = N3.frac (-165545562496389773462069908697451414631529596773412725969909285018926495094823383919584065) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-165545562496389773462069908697451414631529596773412725969909285018926495094823383919584065 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29244161345832753097038614717712945785549045336778541892589368452534953520238350311603215551 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH2)) = N3.frac (29244161345832753097038614717712945785549045336778541892589368452534953520238350311603215551) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29244161345832753097038614717712945785549045336778541892589368452534953520238350311603215551 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29244161345832753097038614717712945785549045336778541892589368452534953520238350311603215551 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH2)) = q11EdgeS004G001082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F03AtanDown ^ 2) 1 4 q11EdgeS004G001082F03AtanH2 q11EdgeS004G001082F03AtanH1 q11EdgeS004G001082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c597f19e47fd77fd : q11EdgeS004G001082F03AtanH0 = N3.frac (1661383586646967541660098671802171277129895737472999237762215421118549495076455033522036742409177079555045211661857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanH0_exact : hsum (-q11EdgeS004G001082F03AtanDown ^ 2) 0 6 = q11EdgeS004G001082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge8 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (-178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F03AtanH0 = N3.frac (1661383586646967541660098671802171277129895737472999237762215421118549495076455033522036742409177079555045211661857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c597f19e47fd77fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F03AtanH1 = N3.frac (29244161345832753097038614717712945785549045336778541892589368452534953520238350311603215551) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_dd95289a5fd9f5fa
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-178407696165195328225 : Int) * (29244161345832753097038614717712945785549045336778541892589368452534953520238350311603215551 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-5217383451993279513569223058639536280764621073909608727540885591795059833674785429994905212603104714912869226975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH1) = N3.frac (-5217383451993279513569223058639536280764621073909608727540885591795059833674785429994905212603104714912869226975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-5217383451993279513569223058639536280764621073909608727540885591795059833674785429994905212603104714912869226975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1661383586646967541660098671802171277129895737472999237762215421118549495076455033522036742409177079555045211661857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH1)) = N3.frac (1661383586646967541660098671802171277129895737472999237762215421118549495076455033522036742409177079555045211661857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1661383586646967541660098671802171277129895737472999237762215421118549495076455033522036742409177079555045211661857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1661383586646967541660098671802171277129895737472999237762215421118549495076455033522036742409177079555045211661857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082F03AtanDown ^ 2)) * q11EdgeS004G001082F03AtanH1)) = q11EdgeS004G001082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F03AtanDown ^ 2) 0 5 q11EdgeS004G001082F03AtanH1 q11EdgeS004G001082F03AtanH0 q11EdgeS004G001082F03AtanH1_exact hBridge33
theorem q11EdgeS004G001082F03AtanP0_exact : (q11EdgeS004G001082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G001082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9f56ea325c3712c9 : q11EdgeS004G001082F03AtanP1 = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanP1_exact : (q11EdgeS004G001082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G001082F03AtanP1 = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9f56ea325c3712c9
  have hBridge2 : q11EdgeS004G001082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge10 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (178407696165195328225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F03AtanP0 * (q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178407696165195328225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (178407696165195328225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F03AtanP0 * (q11EdgeS004G001082F03AtanDown ^ 2)) = q11EdgeS004G001082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F03AtanDown ^ 2) 0 q11EdgeS004G001082F03AtanP0 q11EdgeS004G001082F03AtanP1 q11EdgeS004G001082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_595a8377462bcafd : q11EdgeS004G001082F03AtanP2 = N3.frac (31829306050972651824461535667365481650625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanP2_exact : (q11EdgeS004G001082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G001082F03AtanP2 = N3.frac (31829306050972651824461535667365481650625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_595a8377462bcafd
  have hBridge2 : q11EdgeS004G001082F03AtanP1 = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9f56ea325c3712c9
  have hBridge3 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge10 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178407696165195328225 : Int) * (178407696165195328225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (31829306050972651824461535667365481650625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F03AtanP1 * (q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (31829306050972651824461535667365481650625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31829306050972651824461535667365481650625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (31829306050972651824461535667365481650625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F03AtanP1 * (q11EdgeS004G001082F03AtanDown ^ 2)) = q11EdgeS004G001082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F03AtanDown ^ 2) 1 q11EdgeS004G001082F03AtanP1 q11EdgeS004G001082F03AtanP2 q11EdgeS004G001082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b77ac3f77f8a2143 : q11EdgeS004G001082F03AtanP3 = N3.frac (5678593163090942031276784817677066439676268372310211651390625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanP3_exact : (q11EdgeS004G001082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G001082F03AtanP3 = N3.frac (5678593163090942031276784817677066439676268372310211651390625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b77ac3f77f8a2143
  have hBridge2 : q11EdgeS004G001082F03AtanP2 = N3.frac (31829306050972651824461535667365481650625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_595a8377462bcafd
  have hBridge3 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge10 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31829306050972651824461535667365481650625 : Int) * (178407696165195328225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5678593163090942031276784817677066439676268372310211651390625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F03AtanP2 * (q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (5678593163090942031276784817677066439676268372310211651390625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5678593163090942031276784817677066439676268372310211651390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5678593163090942031276784817677066439676268372310211651390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F03AtanP2 * (q11EdgeS004G001082F03AtanDown ^ 2)) = q11EdgeS004G001082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F03AtanDown ^ 2) 2 q11EdgeS004G001082F03AtanP2 q11EdgeS004G001082F03AtanP3 q11EdgeS004G001082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9ca5ddc23c5dd3b8 : q11EdgeS004G001082F03AtanP4 = N3.frac (1013104723686484267702700241990762179320425798738988374503928517520693574562890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanP4_exact : (q11EdgeS004G001082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G001082F03AtanP4 = N3.frac (1013104723686484267702700241990762179320425798738988374503928517520693574562890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9ca5ddc23c5dd3b8
  have hBridge2 : q11EdgeS004G001082F03AtanP3 = N3.frac (5678593163090942031276784817677066439676268372310211651390625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b77ac3f77f8a2143
  have hBridge3 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge10 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5678593163090942031276784817677066439676268372310211651390625 : Int) * (178407696165195328225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1013104723686484267702700241990762179320425798738988374503928517520693574562890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F03AtanP3 * (q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (1013104723686484267702700241990762179320425798738988374503928517520693574562890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1013104723686484267702700241990762179320425798738988374503928517520693574562890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1013104723686484267702700241990762179320425798738988374503928517520693574562890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F03AtanP3 * (q11EdgeS004G001082F03AtanDown ^ 2)) = q11EdgeS004G001082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F03AtanDown ^ 2) 3 q11EdgeS004G001082F03AtanP3 q11EdgeS004G001082F03AtanP4 q11EdgeS004G001082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bb1db0eb7fd50660 : q11EdgeS004G001082F03AtanP5 = N3.frac (180745679726982451896772663751660666890946898122736668535476005390198265963538161785815227701650390625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanP5_exact : (q11EdgeS004G001082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G001082F03AtanP5 = N3.frac (180745679726982451896772663751660666890946898122736668535476005390198265963538161785815227701650390625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bb1db0eb7fd50660
  have hBridge2 : q11EdgeS004G001082F03AtanP4 = N3.frac (1013104723686484267702700241990762179320425798738988374503928517520693574562890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9ca5ddc23c5dd3b8
  have hBridge3 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge10 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1013104723686484267702700241990762179320425798738988374503928517520693574562890625 : Int) * (178407696165195328225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (180745679726982451896772663751660666890946898122736668535476005390198265963538161785815227701650390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F03AtanP4 * (q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (180745679726982451896772663751660666890946898122736668535476005390198265963538161785815227701650390625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180745679726982451896772663751660666890946898122736668535476005390198265963538161785815227701650390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (180745679726982451896772663751660666890946898122736668535476005390198265963538161785815227701650390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F03AtanP4 * (q11EdgeS004G001082F03AtanDown ^ 2)) = q11EdgeS004G001082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F03AtanDown ^ 2) 4 q11EdgeS004G001082F03AtanP4 q11EdgeS004G001082F03AtanP5 q11EdgeS004G001082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b20fd2f2b42e856 : q11EdgeS004G001082F03AtanP6 = N3.frac (32246420311903190163083635305619129760500463108296537364561088678909842380795735195955072774487720278283498653496337890625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanP6_exact : (q11EdgeS004G001082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G001082F03AtanP6 = N3.frac (32246420311903190163083635305619129760500463108296537364561088678909842380795735195955072774487720278283498653496337890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_2b20fd2f2b42e856
  have hBridge2 : q11EdgeS004G001082F03AtanP5 = N3.frac (180745679726982451896772663751660666890946898122736668535476005390198265963538161785815227701650390625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bb1db0eb7fd50660
  have hBridge3 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13356934385 : Int) * (13356934385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (178407696165195328225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F03AtanDown ^ 2) = (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanDown) := pow_two q11EdgeS004G001082F03AtanDown
  have hBridge10 : (q11EdgeS004G001082F03AtanDown ^ 2) = N3.frac (178407696165195328225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180745679726982451896772663751660666890946898122736668535476005390198265963538161785815227701650390625 : Int) * (178407696165195328225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (32246420311903190163083635305619129760500463108296537364561088678909842380795735195955072774487720278283498653496337890625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F03AtanP5 * (q11EdgeS004G001082F03AtanDown ^ 2)) = N3.frac (32246420311903190163083635305619129760500463108296537364561088678909842380795735195955072774487720278283498653496337890625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32246420311903190163083635305619129760500463108296537364561088678909842380795735195955072774487720278283498653496337890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (32246420311903190163083635305619129760500463108296537364561088678909842380795735195955072774487720278283498653496337890625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F03AtanP5 * (q11EdgeS004G001082F03AtanDown ^ 2)) = q11EdgeS004G001082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F03AtanDown ^ 2) 5 q11EdgeS004G001082F03AtanP5 q11EdgeS004G001082F03AtanP6 q11EdgeS004G001082F03AtanP5_exact hBridge19
def q11EdgeS004G001082F03AtanSeries : QI := ⟨((5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315 : Rat) / (9009 * 2 ^ 481)), ((5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS004G001082F03AtanShifted : QI := ⟨((5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315 : Rat) / (9009 * 2 ^ 481)), ((5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS004G001082F03AtanPositive : QI := ⟨((7906373829119937600363426885992467415033165328080139948583025979582289458701299157281447373923900986472574838930887048377680683688883831024407295382923691120044139 : Rat) / (859165191650390625 * 2 ^ 481)), ((7906373829124873239038444407959672917799972227191688645427201706665070569224956997358266958211630464613796860044309779505315000958368402504738124464167881490913173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS004G001082F03AtanValue : QI := ⟨((405146966969 : Rat) / 274877906944), ((810293933939 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d37cb03e45891b23 : q11EdgeS004G001082F03AtanSeries.lo = N3.frac (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16a1d4e899c8bf06 : q11EdgeS004G001082F03AtanSeries.hi = N3.frac (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanSeries_exact : atser q11EdgeS004G001082F03AtanRatio = q11EdgeS004G001082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082F03AtanRatio q11EdgeS004G001082F03AtanDown q11EdgeS004G001082F03AtanUp q11EdgeS004G001082F03AtanH0 q11EdgeS004G001082F03AtanP6 q11EdgeS004G001082F03AtanSeries
    q11EdgeS004G001082F03AtanDown_exact q11EdgeS004G001082F03AtanUp_exact q11EdgeS004G001082F03AtanH0_exact q11EdgeS004G001082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F03AtanDown = N3.frac (13356934385) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G001082F03AtanUp = N3.frac (106855475081) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082F03AtanH0 = N3.frac (1661383586646967541660098671802171277129895737472999237762215421118549495076455033522036742409177079555045211661857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c597f19e47fd77fd
  have hBridge7 : q11EdgeS004G001082F03AtanP6 = N3.frac (32246420311903190163083635305619129760500463108296537364561088678909842380795735195955072774487720278283498653496337890625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_2b20fd2f2b42e856
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (13356934385 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13356934385 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G001082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (13356934385 : Int) * (1661383586646967541660098671802171277129895737472999237762215421118549495076455033522036742409177079555045211661857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (22190991555159507613178691931887251449155668487318036527944925612115608912111090441156820219918525073462663887875860756252945 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanH0) = N3.frac (22190991555159507613178691931887251449155668487318036527944925612115608912111090441156820219918525073462663887875860756252945) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13356934385 : Int) * (32246420311903190163083635305619129760500463108296537364561088678909842380795735195955072774487720278283498653496337890625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (430713320257222145480485566044424138011805450499629998701143285808365098010980819100207024456732381745266631942986436042867431640625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanP6) = N3.frac (430713320257222145480485566044424138011805450499629998701143285808365098010980819100207024456732381745266631942986436042867431640625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (430713320257222145480485566044424138011805450499629998701143285808365098010980819100207024456732381745266631942986436042867431640625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (430713320257222145480485566044424138011805450499629998701143285808365098010980819100207024456732381745266631942986436042867431640625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanP6) / (13 : Rat)) = N3.frac (430713320257222145480485566044424138011805450499629998701143285808365098010980819100207024456732381745266631942986436042867431640625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((22190991555159507613178691931887251449155668487318036527944925612115608912111090441156820219918525073462663887875860756252945 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (430713320257222145480485566044424138011805450499629998701143285808365098010980819100207024456732381745266631942986436042867431640625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanH0) - ((q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanP6) / (13 : Rat))) = N3.frac (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((22190991555159507613178691931887251449155668487318036527944925612115608912111090441156820219918525073462663887875860756252945 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (430713320257222145480485566044424138011805450499629998701143285808365098010980819100207024456732381745266631942986436042867431640625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5449287726570185814809946531466427472769270574178099229427390643323789826249597180311539376662231348860518211479931329055156323219590878313352358565 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanH0) + ((q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanP6) / (13 : Rat))) = N3.frac (5449287726570185814809946531466427472769270574178099229427390643323789826249597180311539376662231348860518211479931329055156323219590878313352358565) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((106855475081 : Int) * 137438953472 - (13356934385 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G001082F03AtanUp - q11EdgeS004G001082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((5449287726570185814809946531466427472769270574178099229427390643323789826249597180311539376662231348860518211479931329055156323219590878313352358565 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanH0) + ((q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G001082F03AtanUp - q11EdgeS004G001082F03AtanDown)) = N3.frac (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G001082F03AtanSeries.lo = N3.frac (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d37cb03e45891b23
  have hBridge52 : q11EdgeS004G001082F03AtanSeries.hi = N3.frac (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_16a1d4e899c8bf06
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanH0) - ((q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanP6) / (13 : Rat))) = q11EdgeS004G001082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanH0) + ((q11EdgeS004G001082F03AtanDown * q11EdgeS004G001082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G001082F03AtanUp - q11EdgeS004G001082F03AtanDown)) = q11EdgeS004G001082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_521e17ab5b5a6a68 : q11EdgeS004G001082F03AtanShifted.lo = N3.frac (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cec343f03b287df : q11EdgeS004G001082F03AtanShifted.hi = N3.frac (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanShifted_exact : atanS q11EdgeS004G001082F03AtanReduced = q11EdgeS004G001082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082F03AtanReduced q11EdgeS004G001082F03AtanRatio q11EdgeS004G001082F03AtanIndex q11EdgeS004G001082F03AtanSeries q11EdgeS004G001082F03AtanShifted
    q11EdgeS004G001082F03AtanIndex_exact q11EdgeS004G001082F03AtanRatio_exact q11EdgeS004G001082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F03AtanSeries.lo = N3.frac (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d37cb03e45891b23
  have hBridge5 : q11EdgeS004G001082F03AtanSeries.hi = N3.frac (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_16a1d4e899c8bf06
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G001082F03AtanSeries.lo) = N3.frac (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G001082F03AtanSeries.hi) = N3.frac (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G001082F03AtanShifted.lo = N3.frac (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_521e17ab5b5a6a68
  have hBridge17 : q11EdgeS004G001082F03AtanShifted.hi = N3.frac (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1cec343f03b287df
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G001082F03AtanSeries.lo) = q11EdgeS004G001082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G001082F03AtanSeries.hi) = q11EdgeS004G001082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G001082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e081880ebd6b1f51 : q11EdgeS004G001082F03AtanPositive.lo = N3.frac (7906373829119937600363426885992467415033165328080139948583025979582289458701299157281447373923900986472574838930887048377680683688883831024407295382923691120044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0126662a0df893a : q11EdgeS004G001082F03AtanPositive.hi = N3.frac (7906373829124873239038444407959672917799972227191688645427201706665070569224956997358266958211630464613796860044309779505315000958368402504738124464167881490913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G001082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F03AtanPositive_exact : atanP q11EdgeS004G001082F03AtanMagnitude = q11EdgeS004G001082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082F03AtanMagnitude q11EdgeS004G001082F03AtanReduced q11EdgeS004G001082F03AtanShifted q11EdgeS004G001082F03AtanPositive
    q11EdgeS004G001082F03AtanReduced_exact q11EdgeS004G001082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F03AtanMagnitude = N3.frac (10222256705586635126743) (993444788650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt7 : (1 : Int) * 993444788650000000000 < (10222256705586635126743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9228811916936635126742 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082F03AtanShifted.lo = N3.frac (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_521e17ab5b5a6a68
  have hBridge24 : q11EdgeS004G001082F03AtanShifted.hi = N3.frac (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1cec343f03b287df
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (5449287726621342768459783425817668552341638018318661378008891021488445648159115768956958141437588029922083023684125934970397354446178481642041338533 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7906373829119937600363426885992467415033165328080139948583025979582289458701299157281447373923900986472574838930887048377680683688883831024407295382923691120044139 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082F03AtanShifted.hi) = N3.frac (7906373829119937600363426885992467415033165328080139948583025979582289458701299157281447373923900986472574838930887048377680683688883831024407295382923691120044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (5449287726569588846148070021572791519774733002322814867072998156145590041655466786285696157246958461924621180398832389503283344019235464053098452315 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7906373829124873239038444407959672917799972227191688645427201706665070569224956997358266958211630464613796860044309779505315000958368402504738124464167881490913173 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082F03AtanShifted.lo) = N3.frac (7906373829124873239038444407959672917799972227191688645427201706665070569224956997358266958211630464613796860044309779505315000958368402504738124464167881490913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082F03AtanPositive.lo = N3.frac (7906373829119937600363426885992467415033165328080139948583025979582289458701299157281447373923900986472574838930887048377680683688883831024407295382923691120044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e081880ebd6b1f51
  have hBridge46 : q11EdgeS004G001082F03AtanPositive.hi = N3.frac (7906373829124873239038444407959672917799972227191688645427201706665070569224956997358266958211630464613796860044309779505315000958368402504738124464167881490913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a0126662a0df893a
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (7906373829119937600363426885992467415033165328080139948583025979582289458701299157281447373923900986472574838930887048377680683688883831024407295382923691120044139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7906373829119937600363426885992467415033165328080139948583025979582289458701299157281447373923900986472574838930887048377680683688883831024407295382923691120044139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082F03AtanShifted.hi) = q11EdgeS004G001082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (7906373829124873239038444407959672917799972227191688645427201706665070569224956997358266958211630464613796860044309779505315000958368402504738124464167881490913173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7906373829124873239038444407959672917799972227191688645427201706665070569224956997358266958211630464613796860044309779505315000958368402504738124464167881490913173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082F03AtanShifted.lo) = q11EdgeS004G001082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082F03AtanValue_exact : atanI q11EdgeS004G001082F03AtanArgument = q11EdgeS004G001082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082F03AtanArgument q11EdgeS004G001082F03AtanMagnitude q11EdgeS004G001082F03AtanPositive q11EdgeS004G001082F03AtanValue
    q11EdgeS004G001082F03AtanMagnitude_exact q11EdgeS004G001082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F03AtanArgument = N3.frac (10222256705586635126743) (993444788650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (993444788650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993444788649999999999 rfl
  have hInt7 : (0 : Int) * 993444788650000000000 ≤ (10222256705586635126743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10222256705586635126743 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082F03AtanPositive.lo = N3.frac (7906373829119937600363426885992467415033165328080139948583025979582289458701299157281447373923900986472574838930887048377680683688883831024407295382923691120044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e081880ebd6b1f51
  have hBridge10 : q11EdgeS004G001082F03AtanPositive.hi = N3.frac (7906373829124873239038444407959672917799972227191688645427201706665070569224956997358266958211630464613796860044309779505315000958368402504738124464167881490913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a0126662a0df893a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1620587867876 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (7906373829119937600363426885992467415033165328080139948583025979582289458701299157281447373923900986472574838930887048377680683688883831024407295382923691120044139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1273808085063586851529527286198126804351592725916261385260598768837399045593235101918608043025209660005973572411235680873197215321354001862720057393967892858404864 rfl
  have hInt13 : (7906373829119937600363426885992467415033165328080139948583025979582289458701299157281447373923900986472574838930887048377680683688883831024407295382923691120044139 : Int) * 1099511627776 < ((1620587867876 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4090387297969550281595169339169349706361816825183272668177615542622137315152627567389832677055928792176582736806742275071835059476983584029836742606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS004G001082F03AtanPositive.lo) = N3.frac (1620587867876) 1099511627776 := root129_rdn_cert (1620587867876 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1620587867878 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (7906373829124873239038444407959672917799972227191688645427201706665070569224956997358266958211630464613796860044309779505315000958368402504738124464167881490913173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1336404815713145161888790697866975677644099042247935241599371190349858185375562437887239377138106448059484288138049921977573781379392266084601563411404597911093247 rfl
  have hInt17 : (7906373829124873239038444407959672917799972227191688645427201706665070569224956997358266958211630464613796860044309779505315000958368402504738124464167881490913173 : Int) * 1099511627776 ≤ (1620587867878 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4027790567319991971235905927500500833069310508851598811838843121109678175370300231421201342943032004123072021079928033967458493418945319807955236588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS004G001082F03AtanPositive.hi) = N3.frac (1620587867878) 1099511627776 := root129_rup_cert (1620587867878 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082F03AtanValue.lo = N3.frac (405146966969) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G001082F03AtanValue.hi = N3.frac (810293933939) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1620587867876 : Int) * 274877906944 = (405146966969 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082F03AtanPositive.lo) = q11EdgeS004G001082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1620587867878 : Int) * 549755813888 = (810293933939 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082F03AtanPositive.hi) = q11EdgeS004G001082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082F03 : EV := ⟨⟨((353735040607 : Rat) / 68719476736), ((707470081215 : Rat) / 137438953472)⟩, ⟨((963659792291 : Rat) / 549755813888), ((1927319584583 : Rat) / 1099511627776)⟩, ⟨((405146966969 : Rat) / 274877906944), ((810293933939 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G001082F03AtU_exact : edge q11EdgeS004G001082F03U q11EdgeS004G001082Y = q11EdgeS004G001082F03 := by
  refine q11Edge082_exact q11EdgeS004G001082F03U q11EdgeS004G001082Y q11EdgeS004G001082F03LogArgument q11EdgeS004G001082F03AtanArgument q11EdgeS004G001082F03LogValue q11EdgeS004G001082F03AtanValue q11EdgeS004G001082F03
    q11EdgeS004G001082F03LogArgument_exact q11EdgeS004G001082F03AtanArgument_exact q11EdgeS004G001082F03LogValue_exact q11EdgeS004G001082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F03U = N3.frac (30666770116759905380229) (5338757572619232605000) := rfl
  have hBridge5 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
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
  have hInt17 : 0 < (5338757572619232605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5338757572619232604999 rfl
  have hInt18 : (0 : Int) * 5338757572619232605000 ≤ (30666770116759905380229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30666770116759905380229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082F03LogValue.lo = N3.frac (963659792291) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G001082F03LogValue.hi = N3.frac (1927319584583) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (963659792291 : Int) * (549755813888 : Int) = (963659792291 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.lo) = N3.frac (963659792291) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1927319584583 : Int) * (1099511627776 : Int) = (1927319584583 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.hi) = N3.frac (1927319584583) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082F03AtanValue.lo = N3.frac (405146966969) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G001082F03AtanValue.hi = N3.frac (810293933939) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((963659792291 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (413903978403 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.lo) - (1 : Rat)) = N3.frac (413903978403) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30666770116759905380229 : Int) * (413903978403 : Int) * (2935013014486009484683761418240000 : Int) = (12693098156097157664834627519194287 : Int) * 5338757572619232605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.lo) - (1 : Rat))) = N3.frac (12693098156097157664834627519194287) (2935013014486009484683761418240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2292978917567194909909188608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (405146966969 : Int) * (2292978917567194909909188608 : Int) = (1886677232684562825477421875 : Int) * 1067751514523846521 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082F03AtanValue.lo) = N3.frac (1886677232684562825477421875) (2292978917567194909909188608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2292978917567194909909188608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2935013014486009484683761418240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12693098156097157664834627519194287 : Int) * 2292978917567194909909188608 + (1886677232684562825477421875 : Int) * 2935013014486009484683761418240000) * (2935013014486009484683761418240000 : Int) = (15108045013933398081445727519194287 : Int) * 2935013014486009484683761418240000 * 2292978917567194909909188608 := rfl
  have hBridge57 : ((q11EdgeS004G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F03AtanValue.lo)) = N3.frac (15108045013933398081445727519194287) (2935013014486009484683761418240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1927319584583 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (827807956807 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.hi) - (1 : Rat)) = N3.frac (827807956807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5870026028972018969367522836480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30666770116759905380229 : Int) * (827807956807 : Int) * (5870026028972018969367522836480000 : Int) = (25386196312224982099786014943768803 : Int) * 5338757572619232605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.hi) - (1 : Rat))) = N3.frac (25386196312224982099786014943768803) (5870026028972018969367522836480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (810293933939 : Int) * (4585957835134389819818377216 : Int) = (3773354465373782423401640625 : Int) * 1067751514523846521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082F03AtanValue.hi) = N3.frac (3773354465373782423401640625) (4585957835134389819818377216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5870026028972018969367522836480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5870026028972018969367522836480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25386196312224982099786014943768803 : Int) * 4585957835134389819818377216 + (3773354465373782423401640625 : Int) * 5870026028972018969367522836480000) * (5870026028972018969367522836480000 : Int) = (30216090027903423601740114943768803 : Int) * 5870026028972018969367522836480000 * 4585957835134389819818377216 := rfl
  have hBridge77 : ((q11EdgeS004G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F03AtanValue.hi)) = N3.frac (30216090027903423601740114943768803) (5870026028972018969367522836480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2935013014486009484683761418240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5659760649712 : Int) * 2935013014486009484683761418240000 ≤ (15108045013933398081445727519194287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2478416213427450675847815822835712 rfl
  have hInt80 : (15108045013933398081445727519194287 : Int) * 1099511627776 < ((5659760649712 : Int)+1) * 2935013014486009484683761418240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456596801058558808835945595404287 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F03AtanValue.lo))) = N3.frac (5659760649712) 1099511627776 := root129_rdn_cert (5659760649712 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5870026028972018969367522836480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5659760649720 : Int)-1) * 5870026028972018969367522836480000 < (30216090027903423601740114943768803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4138945133806720446964699787952127 rfl
  have hInt84 : (30216090027903423601740114943768803 : Int) * 1099511627776 ≤ (5659760649720 : Int) * 5870026028972018969367522836480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1731080895165298522402823048527872 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F03AtanValue.hi))) = N3.frac (5659760649720) 1099511627776 := root129_rup_cert (5659760649720 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082F03.g.lo = N3.frac (353735040607) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5659760649712 : Int) * 68719476736 = (353735040607 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F03AtanValue.lo))) = q11EdgeS004G001082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082F03.g.hi = N3.frac (707470081215) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5659760649720 : Int) * 137438953472 = (707470081215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F03AtanValue.hi))) = q11EdgeS004G001082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082F03.l.lo = N3.frac (963659792291) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (963659792291 : Int) * 549755813888 = (963659792291 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.lo) = q11EdgeS004G001082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082F03.l.hi = N3.frac (1927319584583) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1927319584583 : Int) * 1099511627776 = (1927319584583 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F03LogValue.hi) = q11EdgeS004G001082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082F03.a.lo = N3.frac (405146966969) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (405146966969 : Int) * 274877906944 = (405146966969 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G001082F03AtanValue.lo = q11EdgeS004G001082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082F03.a.hi = N3.frac (810293933939) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (810293933939 : Int) * 549755813888 = (810293933939 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G001082F03AtanValue.hi = q11EdgeS004G001082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082F03_exact : edge (q11EdgeS004G001082X + frequencyEdge 3) q11EdgeS004G001082Y = q11EdgeS004G001082F03 := by
  rw [q11EdgeS004G001082F03U_exact]
  exact q11EdgeS004G001082F03AtU_exact

end Li2Lean.P0.Q11Data
end
