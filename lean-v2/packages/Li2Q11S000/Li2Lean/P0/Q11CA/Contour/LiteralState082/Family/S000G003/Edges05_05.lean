/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G003.Coordinates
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
def q11EdgeS000G003082P05U : Rat := ((3828481530008877550573 : Rat) / 2500018015988219322500)
def q11EdgeS000G003082P05LogArgument : Rat := ((14657507019728668349606446644284176172628329 : Rat) / 6250090080265672444018767104362359006250000)
def q11EdgeS000G003082P05AtanArgument : Rat := ((3828481530008877550573 : Rat) / 15368607925000000000)
theorem q11EdgeS000G003082P05U_exact : q11EdgeS000G003082X - pinnedEdge 5 = q11EdgeS000G003082P05U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 32 - (28 : Int) * 5000036031976438645000) * (2500018015988219322500 : Int) = (3828481530008877550573 : Int) * 5000036031976438645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G003082X - pinnedEdge 5) = N3.frac (3828481530008877550573) (2500018015988219322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082P05U = N3.frac (3828481530008877550573) (2500018015988219322500) := rfl
  have hInt9 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3828481530008877550573 : Int) * 2500018015988219322500 = (3828481530008877550573 : Int) * 2500018015988219322500 := rfl
  have hBridge12 : (q11EdgeS000G003082X - pinnedEdge 5) = q11EdgeS000G003082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082P05LogArgument_exact : q11EdgeS000G003082P05U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082P05LogArgument := by
  have hBridge1 : q11EdgeS000G003082P05U = N3.frac (3828481530008877550573) (2500018015988219322500) := rfl
  have hInt2 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3828481530008877550573 : Int) * (3828481530008877550573 : Int) * (6250090080265672444018767104362359006250000 : Int) = (14657270825619115976800821644284176172628329 : Int) * 2500018015988219322500 * 2500018015988219322500 := rfl
  have hBridge6 : (q11EdgeS000G003082P05U * q11EdgeS000G003082P05U) = N3.frac (14657270825619115976800821644284176172628329) (6250090080265672444018767104362359006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05U ^ 2) = (q11EdgeS000G003082P05U * q11EdgeS000G003082P05U) := pow_two q11EdgeS000G003082P05U
  have hBridge8 : (q11EdgeS000G003082P05U ^ 2) = N3.frac (14657270825619115976800821644284176172628329) (6250090080265672444018767104362359006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt10 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6147443170000000 : Int) * (6147443170000000 : Int) * (1000014412842507591043002736697977441 : Int) = (37791057528379648900000000000000 : Int) * 1000007206395287729 * 1000007206395287729 := rfl
  have hBridge14 : (q11EdgeS000G003082Y * q11EdgeS000G003082Y) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G003082Y ^ 2) = (q11EdgeS000G003082Y * q11EdgeS000G003082Y) := pow_two q11EdgeS000G003082Y
  have hBridge16 : (q11EdgeS000G003082Y ^ 2) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := hBridge15.trans hBridge14
  have hInt17 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14657270825619115976800821644284176172628329 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 6250090080265672444018767104362359006250000) * (6250090080265672444018767104362359006250000 : Int) = (14657507019728668349606446644284176172628329 : Int) * 6250090080265672444018767104362359006250000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082P05U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (14657507019728668349606446644284176172628329) (6250090080265672444018767104362359006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082P05LogArgument = N3.frac (14657507019728668349606446644284176172628329) (6250090080265672444018767104362359006250000) := rfl
  have hInt23 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14657507019728668349606446644284176172628329 : Int) * 6250090080265672444018767104362359006250000 = (14657507019728668349606446644284176172628329 : Int) * 6250090080265672444018767104362359006250000 := rfl
  have hBridge26 : ((q11EdgeS000G003082P05U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082P05AtanArgument_exact : q11EdgeS000G003082P05U / q11EdgeS000G003082Y = q11EdgeS000G003082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G003082P05U = N3.frac (3828481530008877550573) (2500018015988219322500) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15368607925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3828481530008877550573 : Int) * 1000007206395287729 * (15368607925000000000 : Int) = (3828481530008877550573 : Int) * 2500018015988219322500 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082P05U / q11EdgeS000G003082Y) = N3.frac (3828481530008877550573) (15368607925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082P05AtanArgument = N3.frac (3828481530008877550573) (15368607925000000000) := rfl
  have hInt10 : (15368607925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15368607925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3828481530008877550573 : Int) * 15368607925000000000 = (3828481530008877550573 : Int) * 15368607925000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082P05U / q11EdgeS000G003082Y) = q11EdgeS000G003082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082P05LogK : Int := 1
def q11EdgeS000G003082P05LogDown : Rat := ((1289269370155 : Rat) / 1099511627776)
def q11EdgeS000G003082P05LogUp : Rat := ((322317342539 : Rat) / 274877906944)
def q11EdgeS000G003082P05LogY : Rat := ((189757742379 : Rat) / 2388780997931)
theorem q11EdgeS000G003082P05LogK_exact : logRed q11EdgeS000G003082P05LogArgument = q11EdgeS000G003082P05LogK := by
  have hBridge1 : q11EdgeS000G003082P05LogArgument = N3.frac (14657507019728668349606446644284176172628329) (6250090080265672444018767104362359006250000) := rfl
  have hInt2 : (6250090080265672444018767104362359006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1944880423702550131046511701288674798764231 : Int) * 14657507019728668349606446644284176172628329 + (4561070016088671269841897104418170709819274 : Int) * 6250090080265672444018767104362359006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082P05LogArgument.num = (14657507019728668349606446644284176172628329 : Int) ∧ q11EdgeS000G003082P05LogArgument.den = (6250090080265672444018767104362359006250000 : Nat) := N3.canonical hInt2 (-1944880423702550131046511701288674798764231) (4561070016088671269841897104418170709819274) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14657507019728668349606446644284176172628329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14657507019728668349606446644284176172628329 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14657507019728668349606446644284176172628329 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6250090080265672444018767104362359006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6250090080265672444018767104362359006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6250090080265672444018767104362359006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12500180160531344888037534208724718012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14657507019728668349606446644284176172628329 : Int) * 1 * (12500180160531344888037534208724718012500000 : Int) = (14657507019728668349606446644284176172628329 : Int) * 6250090080265672444018767104362359006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082P05LogArgument / pow2z (1 : Int)) = N3.frac (14657507019728668349606446644284176172628329) (12500180160531344888037534208724718012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12500180160531344888037534208724718012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500180160531344888037534208724718012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14657507019728668349606446644284176172628329 : Int) * 3 ≤ (4 : Int) * 12500180160531344888037534208724718012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6028199582939374503330796902046343532115013 rfl
  have hBridge42 : (q11EdgeS000G003082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12500180160531344888037534208724718012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500180160531344888037534208724718012499999 rfl
  have hInt45 : (2 : Int) * 12500180160531344888037534208724718012500000 ≤ (14657507019728668349606446644284176172628329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18972160738123315272744271515403092492884987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G003082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G003082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14657507019728668349606446644284176172628329 : Int) - (Nat.log2 6250090080265672444018767104362359006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G003082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G003082P05LogDown_exact : rdn (q11EdgeS000G003082P05LogArgument / pow2z q11EdgeS000G003082P05LogK) = q11EdgeS000G003082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G003082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P05LogArgument = N3.frac (14657507019728668349606446644284176172628329) (6250090080265672444018767104362359006250000) := rfl
  have hInt10 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500180160531344888037534208724718012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14657507019728668349606446644284176172628329 : Int) * 1 * (12500180160531344888037534208724718012500000 : Int) = (14657507019728668349606446644284176172628329 : Int) * 6250090080265672444018767104362359006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P05LogArgument / pow2z q11EdgeS000G003082P05LogK) = N3.frac (14657507019728668349606446644284176172628329) (12500180160531344888037534208724718012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500180160531344888037534208724718012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289269370155 : Int) * 12500180160531344888037534208724718012500000 ≤ (14657507019728668349606446644284176172628329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7740868993404875558403892129869178103366304 rfl
  have hInt18 : (14657507019728668349606446644284176172628329 : Int) * 1099511627776 < ((1289269370155 : Int)+1) * 12500180160531344888037534208724718012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4759311167126469329633642078855539909133695 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082P05LogArgument / pow2z q11EdgeS000G003082P05LogK)) = N3.frac (1289269370155) 1099511627776 := root129_rdn_cert (1289269370155 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P05LogDown = N3.frac (1289269370155) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289269370155 : Int) * 1099511627776 = (1289269370155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082P05LogArgument / pow2z q11EdgeS000G003082P05LogK)) = q11EdgeS000G003082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P05LogUp_exact : rup (q11EdgeS000G003082P05LogArgument / pow2z q11EdgeS000G003082P05LogK) = q11EdgeS000G003082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G003082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P05LogArgument = N3.frac (14657507019728668349606446644284176172628329) (6250090080265672444018767104362359006250000) := rfl
  have hInt10 : (6250090080265672444018767104362359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500180160531344888037534208724718012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14657507019728668349606446644284176172628329 : Int) * 1 * (12500180160531344888037534208724718012500000 : Int) = (14657507019728668349606446644284176172628329 : Int) * 6250090080265672444018767104362359006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P05LogArgument / pow2z q11EdgeS000G003082P05LogK) = N3.frac (14657507019728668349606446644284176172628329) (12500180160531344888037534208724718012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500180160531344888037534208724718012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289269370156 : Int)-1) * 12500180160531344888037534208724718012500000 < (14657507019728668349606446644284176172628329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7740868993404875558403892129869178103366303 rfl
  have hInt18 : (14657507019728668349606446644284176172628329 : Int) * 1099511627776 ≤ (1289269370156 : Int) * 12500180160531344888037534208724718012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4759311167126469329633642078855539909133696 rfl
  have hBridge19 : (rup (q11EdgeS000G003082P05LogArgument / pow2z q11EdgeS000G003082P05LogK)) = N3.frac (1289269370156) 1099511627776 := root129_rup_cert (1289269370156 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P05LogUp = N3.frac (322317342539) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289269370156 : Int) * 274877906944 = (322317342539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082P05LogArgument / pow2z q11EdgeS000G003082P05LogK)) = q11EdgeS000G003082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P05LogY_exact : logCoordinate q11EdgeS000G003082P05LogDown = q11EdgeS000G003082P05LogY := by
  have hBridge1 : q11EdgeS000G003082P05LogDown = N3.frac (1289269370155) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289269370155 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189757742379 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082P05LogDown - (1 : Rat)) = N3.frac (189757742379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289269370155 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388780997931 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082P05LogDown + (1 : Rat)) = N3.frac (2388780997931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189757742379 : Int) * 1099511627776 * (2388780997931 : Int) = (189757742379 : Int) * 1099511627776 * (2388780997931 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082P05LogDown - (1 : Rat)) / (q11EdgeS000G003082P05LogDown + (1 : Rat))) = N3.frac (189757742379) (2388780997931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082P05LogDown = ((q11EdgeS000G003082P05LogDown - (1 : Rat)) / (q11EdgeS000G003082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082P05LogDown = N3.frac (189757742379) (2388780997931) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt23 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189757742379 : Int) * 2388780997931 = (189757742379 : Int) * 2388780997931 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082P05LogDown = q11EdgeS000G003082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082P05LogH0 : Rat := ((2334210917335479962932468941387850054357953800545176055992580982566673131421623181440016941248794514314392573228427048821157932 : Rat) / 2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385)
def q11EdgeS000G003082P05LogH1 : Rat := ((409751010436763891935296968856567552258359024483683729849696506871824763335554815498218412289890464001 : Rat) / 1224595530090174600616902630559042649086653831735206231396990881214658364929224099652727035945309800355)
def q11EdgeS000G003082P05LogH2 : Rat := ((14371809713812303737297475921557365942590296220879365905818261988760450788192 : Rat) / 71535026726306512039971448725975327873783420260771937485375676675404035166185)
def q11EdgeS000G003082P05LogH3 : Rat := ((359944274184777498371818471808291488803071563417351 : Rat) / 2507240924694492992944711187958507014505131502912317)
def q11EdgeS000G003082P05LogH4 : Rat := ((63093093223973440882305140 : Rat) / 564921190951546198401795339)
def q11EdgeS000G003082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P05LogP1 : Rat := ((36008000792774932579641 : Rat) / 5706274656076224226280761)
def q11EdgeS000G003082P05LogP2 : Rat := ((1296576121092480173147519982654333054807688881 : Rat) / 32561570450577831077204041402058532655910798739121)
def q11EdgeS000G003082P05LogP3 : Rat := ((46687113996191073058159313919956904898346958523306091933714682671721 : Rat) / 185805264224172758545380386301234617853982909768238798663313445910140351081)
def q11EdgeS000G003082P05LogP4 : Rat := ((1681109637787221809346592222185280148144688886102423026252735126987402265025506476491032161 : Rat) / 1060255870207943377157491455029474155053379940896282451425966130921782134137856363335694403415852641)
def q11EdgeS000G003082P05LogP5 : Rat := ((60533397170183862666701564666732217740526380516829676521048256754603271230649274459835797520675219586326424834201 : Rat) / 6050111201123629926323078251722360360763466216936712545115228474916651332360975362869817346730036528468364516087719069339801)
def q11EdgeS000G003082P05LogP6 : Rat := ((2179686613293340387311732962733909629352672136094327373942129017931453436159300705100297012274910514657189217746614141974644266653101841 : Rat) / 34523596213414653216518742988091178402542947942842258350859745389335685932432845180751600197359592686223814389340555434715570522450626755845937868561)
theorem q11EdgeS000G003082P05LogH6_exact : hsum (q11EdgeS000G003082P05LogY ^ 2) 6 0 = q11EdgeS000G003082P05LogH6 := by
  have hBridge1 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt2 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge6 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge8 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082P05LogH5_exact : hsum (q11EdgeS000G003082P05LogY ^ 2) 5 1 = q11EdgeS000G003082P05LogH5 := by
  have hBridge1 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt2 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge6 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge8 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36008000792774932579641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5706274656076224226280761 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH6)) = q11EdgeS000G003082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P05LogY ^ 2) 5 0 q11EdgeS000G003082P05LogH6 q11EdgeS000G003082P05LogH5 q11EdgeS000G003082P05LogH6_exact hBridge32
theorem q11EdgeS000G003082P05LogH4_exact : hsum (q11EdgeS000G003082P05LogY ^ 2) 4 2 = q11EdgeS000G003082P05LogH4 := by
  have hBridge1 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt2 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge6 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge8 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P05LogH4 = N3.frac (63093093223973440882305140) (564921190951546198401795339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62769021216838466489088371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36008000792774932579641 : Int) * (1 : Int) * (62769021216838466489088371 : Int) = (36008000792774932579641 : Int) * 5706274656076224226280761 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH5) = N3.frac (36008000792774932579641) (62769021216838466489088371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62769021216838466489088371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564921190951546198401795339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62769021216838466489088371 + (36008000792774932579641 : Int) * 9) * (564921190951546198401795339 : Int) = (63093093223973440882305140 : Int) * 9 * 62769021216838466489088371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH5)) = N3.frac (63093093223973440882305140) (564921190951546198401795339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564921190951546198401795339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564921190951546198401795339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63093093223973440882305140 : Int) * 564921190951546198401795339 = (63093093223973440882305140 : Int) * 564921190951546198401795339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH5)) = q11EdgeS000G003082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P05LogY ^ 2) 4 1 q11EdgeS000G003082P05LogH5 q11EdgeS000G003082P05LogH4 q11EdgeS000G003082P05LogH5_exact hBridge32
theorem q11EdgeS000G003082P05LogH3_exact : hsum (q11EdgeS000G003082P05LogY ^ 2) 3 3 = q11EdgeS000G003082P05LogH3 := by
  have hBridge1 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt2 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge6 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge8 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P05LogH3 = N3.frac (359944274184777498371818471808291488803071563417351) (2507240924694492992944711187958507014505131502912317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P05LogH4 = N3.frac (63093093223973440882305140) (564921190951546198401795339) := rfl
  have hInt19 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564921190951546198401795339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (358177274956356141849244455422643859215018786130331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36008000792774932579641 : Int) * (63093093223973440882305140 : Int) * (358177274956356141849244455422643859215018786130331 : Int) = (252428461203050931796288055092518512578968183860 : Int) * 5706274656076224226280761 * 564921190951546198401795339 := rfl
  have hBridge23 : ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH4) = N3.frac (252428461203050931796288055092518512578968183860) (358177274956356141849244455422643859215018786130331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358177274956356141849244455422643859215018786130331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2507240924694492992944711187958507014505131502912317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 358177274956356141849244455422643859215018786130331 + (252428461203050931796288055092518512578968183860 : Int) * 7) * (2507240924694492992944711187958507014505131502912317 : Int) = (359944274184777498371818471808291488803071563417351 : Int) * 7 * 358177274956356141849244455422643859215018786130331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH4)) = N3.frac (359944274184777498371818471808291488803071563417351) (2507240924694492992944711187958507014505131502912317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2507240924694492992944711187958507014505131502912317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2507240924694492992944711187958507014505131502912317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (359944274184777498371818471808291488803071563417351 : Int) * 2507240924694492992944711187958507014505131502912317 = (359944274184777498371818471808291488803071563417351 : Int) * 2507240924694492992944711187958507014505131502912317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH4)) = q11EdgeS000G003082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P05LogY ^ 2) 3 2 q11EdgeS000G003082P05LogH4 q11EdgeS000G003082P05LogH3 q11EdgeS000G003082P05LogH4_exact hBridge32
theorem q11EdgeS000G003082P05LogH2_exact : hsum (q11EdgeS000G003082P05LogY ^ 2) 2 4 = q11EdgeS000G003082P05LogH2 := by
  have hBridge1 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt2 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge6 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge8 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P05LogH2 = N3.frac (14371809713812303737297475921557365942590296220879365905818261988760450788192) (71535026726306512039971448725975327873783420260771937485375676675404035166185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P05LogH3 = N3.frac (359944274184777498371818471808291488803071563417351) (2507240924694492992944711187958507014505131502912317) := rfl
  have hInt19 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2507240924694492992944711187958507014505131502912317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14307005345261302407994289745195065574756684052154387497075135335080807033237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36008000792774932579641 : Int) * (359944274184777498371818471808291488803071563417351 : Int) * (14307005345261302407994289745195065574756684052154387497075135335080807033237 : Int) = (12960873710200265860637235272460073566722433744995681748625330735928750991 : Int) * 5706274656076224226280761 * 2507240924694492992944711187958507014505131502912317 := rfl
  have hBridge23 : ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH3) = N3.frac (12960873710200265860637235272460073566722433744995681748625330735928750991) (14307005345261302407994289745195065574756684052154387497075135335080807033237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14307005345261302407994289745195065574756684052154387497075135335080807033237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71535026726306512039971448725975327873783420260771937485375676675404035166185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14307005345261302407994289745195065574756684052154387497075135335080807033237 + (12960873710200265860637235272460073566722433744995681748625330735928750991 : Int) * 5) * (71535026726306512039971448725975327873783420260771937485375676675404035166185 : Int) = (14371809713812303737297475921557365942590296220879365905818261988760450788192 : Int) * 5 * 14307005345261302407994289745195065574756684052154387497075135335080807033237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH3)) = N3.frac (14371809713812303737297475921557365942590296220879365905818261988760450788192) (71535026726306512039971448725975327873783420260771937485375676675404035166185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71535026726306512039971448725975327873783420260771937485375676675404035166185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71535026726306512039971448725975327873783420260771937485375676675404035166185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14371809713812303737297475921557365942590296220879365905818261988760450788192 : Int) * 71535026726306512039971448725975327873783420260771937485375676675404035166185 = (14371809713812303737297475921557365942590296220879365905818261988760450788192 : Int) * 71535026726306512039971448725975327873783420260771937485375676675404035166185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH3)) = q11EdgeS000G003082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P05LogY ^ 2) 2 3 q11EdgeS000G003082P05LogH3 q11EdgeS000G003082P05LogH2 q11EdgeS000G003082P05LogH3_exact hBridge32
theorem q11EdgeS000G003082P05LogH1_exact : hsum (q11EdgeS000G003082P05LogY ^ 2) 1 5 = q11EdgeS000G003082P05LogH1 := by
  have hBridge1 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt2 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge6 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge8 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P05LogH1 = N3.frac (409751010436763891935296968856567552258359024483683729849696506871824763335554815498218412289890464001) (1224595530090174600616902630559042649086653831735206231396990881214658364929224099652727035945309800355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P05LogH2 = N3.frac (14371809713812303737297475921557365942590296220879365905818261988760450788192) (71535026726306512039971448725975327873783420260771937485375676675404035166185) := rfl
  have hInt19 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71535026726306512039971448725975327873783420260771937485375676675404035166185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408198510030058200205634210186347549695551277245068743798996960404886121643074699884242345315103266785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36008000792774932579641 : Int) * (14371809713812303737297475921557365942590296220879365905818261988760450788192 : Int) * (408198510030058200205634210186347549695551277245068743798996960404886121643074699884242345315103266785 : Int) = (517500135568563909887586223406667520935915746204995350233182155646213897493371871325355658262399072 : Int) * 5706274656076224226280761 * 71535026726306512039971448725975327873783420260771937485375676675404035166185 := rfl
  have hBridge23 : ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH2) = N3.frac (517500135568563909887586223406667520935915746204995350233182155646213897493371871325355658262399072) (408198510030058200205634210186347549695551277245068743798996960404886121643074699884242345315103266785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (408198510030058200205634210186347549695551277245068743798996960404886121643074699884242345315103266785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1224595530090174600616902630559042649086653831735206231396990881214658364929224099652727035945309800355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 408198510030058200205634210186347549695551277245068743798996960404886121643074699884242345315103266785 + (517500135568563909887586223406667520935915746204995350233182155646213897493371871325355658262399072 : Int) * 3) * (1224595530090174600616902630559042649086653831735206231396990881214658364929224099652727035945309800355 : Int) = (409751010436763891935296968856567552258359024483683729849696506871824763335554815498218412289890464001 : Int) * 3 * 408198510030058200205634210186347549695551277245068743798996960404886121643074699884242345315103266785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH2)) = N3.frac (409751010436763891935296968856567552258359024483683729849696506871824763335554815498218412289890464001) (1224595530090174600616902630559042649086653831735206231396990881214658364929224099652727035945309800355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1224595530090174600616902630559042649086653831735206231396990881214658364929224099652727035945309800355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1224595530090174600616902630559042649086653831735206231396990881214658364929224099652727035945309800355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (409751010436763891935296968856567552258359024483683729849696506871824763335554815498218412289890464001 : Int) * 1224595530090174600616902630559042649086653831735206231396990881214658364929224099652727035945309800355 = (409751010436763891935296968856567552258359024483683729849696506871824763335554815498218412289890464001 : Int) * 1224595530090174600616902630559042649086653831735206231396990881214658364929224099652727035945309800355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH2)) = q11EdgeS000G003082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P05LogY ^ 2) 1 4 q11EdgeS000G003082P05LogH2 q11EdgeS000G003082P05LogH1 q11EdgeS000G003082P05LogH2_exact hBridge32
theorem q11EdgeS000G003082P05LogH0_exact : hsum (q11EdgeS000G003082P05LogY ^ 2) 0 6 = q11EdgeS000G003082P05LogH0 := by
  have hBridge1 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt2 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge6 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge8 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P05LogH0 = N3.frac (2334210917335479962932468941387850054357953800545176055992580982566673131421623181440016941248794514314392573228427048821157932) (2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P05LogH1 = N3.frac (409751010436763891935296968856567552258359024483683729849696506871824763335554815498218412289890464001) (1224595530090174600616902630559042649086653831735206231396990881214658364929224099652727035945309800355) := rfl
  have hInt19 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1224595530090174600616902630559042649086653831735206231396990881214658364929224099652727035945309800355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36008000792774932579641 : Int) * (409751010436763891935296968856567552258359024483683729849696506871824763335554815498218412289890464001 : Int) * (2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 : Int) = (4918104902882441298083814474741315464019307024541726123218019723762368462647666735137262757730450854072234534655207125334547 : Int) * 5706274656076224226280761 * 1224595530090174600616902630559042649086653831735206231396990881214658364929224099652727035945309800355 := rfl
  have hBridge23 : ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH1) = N3.frac (4918104902882441298083814474741315464019307024541726123218019723762368462647666735137262757730450854072234534655207125334547) (2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 + (4918104902882441298083814474741315464019307024541726123218019723762368462647666735137262757730450854072234534655207125334547 : Int) * 1) * (2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 : Int) = (2334210917335479962932468941387850054357953800545176055992580982566673131421623181440016941248794514314392573228427048821157932 : Int) * 1 * 2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH1)) = N3.frac (2334210917335479962932468941387850054357953800545176055992580982566673131421623181440016941248794514314392573228427048821157932) (2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2334210917335479962932468941387850054357953800545176055992580982566673131421623181440016941248794514314392573228427048821157932 : Int) * 2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 = (2334210917335479962932468941387850054357953800545176055992580982566673131421623181440016941248794514314392573228427048821157932 : Int) * 2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P05LogY ^ 2) * q11EdgeS000G003082P05LogH1)) = q11EdgeS000G003082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P05LogY ^ 2) 0 5 q11EdgeS000G003082P05LogH1 q11EdgeS000G003082P05LogH0 q11EdgeS000G003082P05LogH1_exact hBridge32
theorem q11EdgeS000G003082P05LogP0_exact : (q11EdgeS000G003082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P05LogP0 := by
  have hBridge1 : q11EdgeS000G003082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082P05LogP1_exact : (q11EdgeS000G003082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P05LogP1 := by
  have hBridge1 : q11EdgeS000G003082P05LogP1 = N3.frac (36008000792774932579641) (5706274656076224226280761) := rfl
  have hBridge2 : q11EdgeS000G003082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt4 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge8 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge10 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (36008000792774932579641 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 1 * 5706274656076224226280761 := rfl
  have hBridge15 : (q11EdgeS000G003082P05LogP0 * (q11EdgeS000G003082P05LogY ^ 2)) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36008000792774932579641 : Int) * 5706274656076224226280761 = (36008000792774932579641 : Int) * 5706274656076224226280761 := rfl
  have hBridge19 : (q11EdgeS000G003082P05LogP0 * (q11EdgeS000G003082P05LogY ^ 2)) = q11EdgeS000G003082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P05LogY ^ 2) 0 q11EdgeS000G003082P05LogP0 q11EdgeS000G003082P05LogP1 q11EdgeS000G003082P05LogP0_exact hBridge19
theorem q11EdgeS000G003082P05LogP2_exact : (q11EdgeS000G003082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P05LogP2 := by
  have hBridge1 : q11EdgeS000G003082P05LogP2 = N3.frac (1296576121092480173147519982654333054807688881) (32561570450577831077204041402058532655910798739121) := rfl
  have hBridge2 : q11EdgeS000G003082P05LogP1 = N3.frac (36008000792774932579641) (5706274656076224226280761) := rfl
  have hBridge3 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt4 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge8 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge10 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge9.trans hBridge8
  have hInt11 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32561570450577831077204041402058532655910798739121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36008000792774932579641 : Int) * (36008000792774932579641 : Int) * (32561570450577831077204041402058532655910798739121 : Int) = (1296576121092480173147519982654333054807688881 : Int) * 5706274656076224226280761 * 5706274656076224226280761 := rfl
  have hBridge15 : (q11EdgeS000G003082P05LogP1 * (q11EdgeS000G003082P05LogY ^ 2)) = N3.frac (1296576121092480173147519982654333054807688881) (32561570450577831077204041402058532655910798739121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32561570450577831077204041402058532655910798739121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32561570450577831077204041402058532655910798739121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1296576121092480173147519982654333054807688881 : Int) * 32561570450577831077204041402058532655910798739121 = (1296576121092480173147519982654333054807688881 : Int) * 32561570450577831077204041402058532655910798739121 := rfl
  have hBridge19 : (q11EdgeS000G003082P05LogP1 * (q11EdgeS000G003082P05LogY ^ 2)) = q11EdgeS000G003082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P05LogY ^ 2) 1 q11EdgeS000G003082P05LogP1 q11EdgeS000G003082P05LogP2 q11EdgeS000G003082P05LogP1_exact hBridge19
theorem q11EdgeS000G003082P05LogP3_exact : (q11EdgeS000G003082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P05LogP3 := by
  have hBridge1 : q11EdgeS000G003082P05LogP3 = N3.frac (46687113996191073058159313919956904898346958523306091933714682671721) (185805264224172758545380386301234617853982909768238798663313445910140351081) := rfl
  have hBridge2 : q11EdgeS000G003082P05LogP2 = N3.frac (1296576121092480173147519982654333054807688881) (32561570450577831077204041402058532655910798739121) := rfl
  have hBridge3 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt4 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge8 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge10 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge9.trans hBridge8
  have hInt11 : (32561570450577831077204041402058532655910798739121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185805264224172758545380386301234617853982909768238798663313445910140351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1296576121092480173147519982654333054807688881 : Int) * (36008000792774932579641 : Int) * (185805264224172758545380386301234617853982909768238798663313445910140351081 : Int) = (46687113996191073058159313919956904898346958523306091933714682671721 : Int) * 32561570450577831077204041402058532655910798739121 * 5706274656076224226280761 := rfl
  have hBridge15 : (q11EdgeS000G003082P05LogP2 * (q11EdgeS000G003082P05LogY ^ 2)) = N3.frac (46687113996191073058159313919956904898346958523306091933714682671721) (185805264224172758545380386301234617853982909768238798663313445910140351081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185805264224172758545380386301234617853982909768238798663313445910140351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185805264224172758545380386301234617853982909768238798663313445910140351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46687113996191073058159313919956904898346958523306091933714682671721 : Int) * 185805264224172758545380386301234617853982909768238798663313445910140351081 = (46687113996191073058159313919956904898346958523306091933714682671721 : Int) * 185805264224172758545380386301234617853982909768238798663313445910140351081 := rfl
  have hBridge19 : (q11EdgeS000G003082P05LogP2 * (q11EdgeS000G003082P05LogY ^ 2)) = q11EdgeS000G003082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P05LogY ^ 2) 2 q11EdgeS000G003082P05LogP2 q11EdgeS000G003082P05LogP3 q11EdgeS000G003082P05LogP2_exact hBridge19
theorem q11EdgeS000G003082P05LogP4_exact : (q11EdgeS000G003082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P05LogP4 := by
  have hBridge1 : q11EdgeS000G003082P05LogP4 = N3.frac (1681109637787221809346592222185280148144688886102423026252735126987402265025506476491032161) (1060255870207943377157491455029474155053379940896282451425966130921782134137856363335694403415852641) := rfl
  have hBridge2 : q11EdgeS000G003082P05LogP3 = N3.frac (46687113996191073058159313919956904898346958523306091933714682671721) (185805264224172758545380386301234617853982909768238798663313445910140351081) := rfl
  have hBridge3 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt4 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge8 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge10 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge9.trans hBridge8
  have hInt11 : (185805264224172758545380386301234617853982909768238798663313445910140351081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1060255870207943377157491455029474155053379940896282451425966130921782134137856363335694403415852641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46687113996191073058159313919956904898346958523306091933714682671721 : Int) * (36008000792774932579641 : Int) * (1060255870207943377157491455029474155053379940896282451425966130921782134137856363335694403415852641 : Int) = (1681109637787221809346592222185280148144688886102423026252735126987402265025506476491032161 : Int) * 185805264224172758545380386301234617853982909768238798663313445910140351081 * 5706274656076224226280761 := rfl
  have hBridge15 : (q11EdgeS000G003082P05LogP3 * (q11EdgeS000G003082P05LogY ^ 2)) = N3.frac (1681109637787221809346592222185280148144688886102423026252735126987402265025506476491032161) (1060255870207943377157491455029474155053379940896282451425966130921782134137856363335694403415852641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1060255870207943377157491455029474155053379940896282451425966130921782134137856363335694403415852641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1060255870207943377157491455029474155053379940896282451425966130921782134137856363335694403415852641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1681109637787221809346592222185280148144688886102423026252735126987402265025506476491032161 : Int) * 1060255870207943377157491455029474155053379940896282451425966130921782134137856363335694403415852641 = (1681109637787221809346592222185280148144688886102423026252735126987402265025506476491032161 : Int) * 1060255870207943377157491455029474155053379940896282451425966130921782134137856363335694403415852641 := rfl
  have hBridge19 : (q11EdgeS000G003082P05LogP3 * (q11EdgeS000G003082P05LogY ^ 2)) = q11EdgeS000G003082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P05LogY ^ 2) 3 q11EdgeS000G003082P05LogP3 q11EdgeS000G003082P05LogP4 q11EdgeS000G003082P05LogP3_exact hBridge19
theorem q11EdgeS000G003082P05LogP5_exact : (q11EdgeS000G003082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P05LogP5 := by
  have hBridge1 : q11EdgeS000G003082P05LogP5 = N3.frac (60533397170183862666701564666732217740526380516829676521048256754603271230649274459835797520675219586326424834201) (6050111201123629926323078251722360360763466216936712545115228474916651332360975362869817346730036528468364516087719069339801) := rfl
  have hBridge2 : q11EdgeS000G003082P05LogP4 = N3.frac (1681109637787221809346592222185280148144688886102423026252735126987402265025506476491032161) (1060255870207943377157491455029474155053379940896282451425966130921782134137856363335694403415852641) := rfl
  have hBridge3 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt4 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge8 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge10 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge9.trans hBridge8
  have hInt11 : (1060255870207943377157491455029474155053379940896282451425966130921782134137856363335694403415852641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6050111201123629926323078251722360360763466216936712545115228474916651332360975362869817346730036528468364516087719069339801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1681109637787221809346592222185280148144688886102423026252735126987402265025506476491032161 : Int) * (36008000792774932579641 : Int) * (6050111201123629926323078251722360360763466216936712545115228474916651332360975362869817346730036528468364516087719069339801 : Int) = (60533397170183862666701564666732217740526380516829676521048256754603271230649274459835797520675219586326424834201 : Int) * 1060255870207943377157491455029474155053379940896282451425966130921782134137856363335694403415852641 * 5706274656076224226280761 := rfl
  have hBridge15 : (q11EdgeS000G003082P05LogP4 * (q11EdgeS000G003082P05LogY ^ 2)) = N3.frac (60533397170183862666701564666732217740526380516829676521048256754603271230649274459835797520675219586326424834201) (6050111201123629926323078251722360360763466216936712545115228474916651332360975362869817346730036528468364516087719069339801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6050111201123629926323078251722360360763466216936712545115228474916651332360975362869817346730036528468364516087719069339801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6050111201123629926323078251722360360763466216936712545115228474916651332360975362869817346730036528468364516087719069339801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60533397170183862666701564666732217740526380516829676521048256754603271230649274459835797520675219586326424834201 : Int) * 6050111201123629926323078251722360360763466216936712545115228474916651332360975362869817346730036528468364516087719069339801 = (60533397170183862666701564666732217740526380516829676521048256754603271230649274459835797520675219586326424834201 : Int) * 6050111201123629926323078251722360360763466216936712545115228474916651332360975362869817346730036528468364516087719069339801 := rfl
  have hBridge19 : (q11EdgeS000G003082P05LogP4 * (q11EdgeS000G003082P05LogY ^ 2)) = q11EdgeS000G003082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P05LogY ^ 2) 4 q11EdgeS000G003082P05LogP4 q11EdgeS000G003082P05LogP5 q11EdgeS000G003082P05LogP4_exact hBridge19
theorem q11EdgeS000G003082P05LogP6_exact : (q11EdgeS000G003082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P05LogP6 := by
  have hBridge1 : q11EdgeS000G003082P05LogP6 = N3.frac (2179686613293340387311732962733909629352672136094327373942129017931453436159300705100297012274910514657189217746614141974644266653101841) (34523596213414653216518742988091178402542947942842258350859745389335685932432845180751600197359592686223814389340555434715570522450626755845937868561) := rfl
  have hBridge2 : q11EdgeS000G003082P05LogP5 = N3.frac (60533397170183862666701564666732217740526380516829676521048256754603271230649274459835797520675219586326424834201) (6050111201123629926323078251722360360763466216936712545115228474916651332360975362869817346730036528468364516087719069339801) := rfl
  have hBridge3 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hInt4 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge8 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge10 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge9.trans hBridge8
  have hInt11 : (6050111201123629926323078251722360360763466216936712545115228474916651332360975362869817346730036528468364516087719069339801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34523596213414653216518742988091178402542947942842258350859745389335685932432845180751600197359592686223814389340555434715570522450626755845937868561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60533397170183862666701564666732217740526380516829676521048256754603271230649274459835797520675219586326424834201 : Int) * (36008000792774932579641 : Int) * (34523596213414653216518742988091178402542947942842258350859745389335685932432845180751600197359592686223814389340555434715570522450626755845937868561 : Int) = (2179686613293340387311732962733909629352672136094327373942129017931453436159300705100297012274910514657189217746614141974644266653101841 : Int) * 6050111201123629926323078251722360360763466216936712545115228474916651332360975362869817346730036528468364516087719069339801 * 5706274656076224226280761 := rfl
  have hBridge15 : (q11EdgeS000G003082P05LogP5 * (q11EdgeS000G003082P05LogY ^ 2)) = N3.frac (2179686613293340387311732962733909629352672136094327373942129017931453436159300705100297012274910514657189217746614141974644266653101841) (34523596213414653216518742988091178402542947942842258350859745389335685932432845180751600197359592686223814389340555434715570522450626755845937868561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34523596213414653216518742988091178402542947942842258350859745389335685932432845180751600197359592686223814389340555434715570522450626755845937868561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34523596213414653216518742988091178402542947942842258350859745389335685932432845180751600197359592686223814389340555434715570522450626755845937868561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2179686613293340387311732962733909629352672136094327373942129017931453436159300705100297012274910514657189217746614141974644266653101841 : Int) * 34523596213414653216518742988091178402542947942842258350859745389335685932432845180751600197359592686223814389340555434715570522450626755845937868561 = (2179686613293340387311732962733909629352672136094327373942129017931453436159300705100297012274910514657189217746614141974644266653101841 : Int) * 34523596213414653216518742988091178402542947942842258350859745389335685932432845180751600197359592686223814389340555434715570522450626755845937868561 := rfl
  have hBridge19 : (q11EdgeS000G003082P05LogP5 * (q11EdgeS000G003082P05LogY ^ 2)) = q11EdgeS000G003082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P05LogY ^ 2) 5 q11EdgeS000G003082P05LogP5 q11EdgeS000G003082P05LogP6 q11EdgeS000G003082P05LogP5_exact hBridge19
def q11EdgeS000G003082P05LogPositive : QI := ⟨((937176160151 : Rat) / 1099511627776), ((937176160153 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082P05LogPositive_exact : logPos q11EdgeS000G003082P05LogArgument q11EdgeS000G003082P05LogK = q11EdgeS000G003082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082P05LogArgument q11EdgeS000G003082P05LogK q11EdgeS000G003082P05LogDown q11EdgeS000G003082P05LogUp q11EdgeS000G003082P05LogY q11EdgeS000G003082P05LogH0 q11EdgeS000G003082P05LogP6 q11EdgeS000G003082P05LogPositive
    q11EdgeS000G003082P05LogDown_exact q11EdgeS000G003082P05LogUp_exact q11EdgeS000G003082P05LogY_exact q11EdgeS000G003082P05LogH0_exact q11EdgeS000G003082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P05LogDown = N3.frac (1289269370155) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P05LogUp = N3.frac (322317342539) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G003082P05LogY = N3.frac (189757742379) (2388780997931) := rfl
  have hBridge7 : q11EdgeS000G003082P05LogH0 = N3.frac (2334210917335479962932468941387850054357953800545176055992580982566673131421623181440016941248794514314392573228427048821157932) (2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385) := rfl
  have hBridge8 : q11EdgeS000G003082P05LogP6 = N3.frac (2179686613293340387311732962733909629352672136094327373942129017931453436159300705100297012274910514657189217746614141974644266653101841) (34523596213414653216518742988091178402542947942842258350859745389335685932432845180751600197359592686223814389340555434715570522450626755845937868561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289269370155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289269370154 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388780997931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388780997930 rfl
  have hInt15 : (0 : Int) * 2388780997931 ≤ (189757742379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189757742379 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G003082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189757742379 : Int) * (2334210917335479962932468941387850054357953800545176055992580982566673131421623181440016941248794514314392573228427048821157932 : Int) * (5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435 : Int) = (442934593909995271922455910754294501335537743533435467784239461225181450263405581693709108978884327991578933722550752249600542504928400228 : Int) * 2388780997931 * 2329292812432597521634385126913108738893934493520634329869362962842910762958975514704879678491064063460320338693771841695823385 := rfl
  have hBridge21 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogH0) = N3.frac (442934593909995271922455910754294501335537743533435467784239461225181450263405581693709108978884327991578933722550752249600542504928400228) (5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (442934593909995271922455910754294501335537743533435467784239461225181450263405581693709108978884327991578933722550752249600542504928400228 : Int) * (5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435 : Int) = (885869187819990543844911821508589002671075487066870935568478922450362900526811163387418217957768655983157867445101504499201085009856800456 : Int) * 1 * 5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogH0)) = N3.frac (885869187819990543844911821508589002671075487066870935568478922450362900526811163387418217957768655983157867445101504499201085009856800456) (5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34523596213414653216518742988091178402542947942842258350859745389335685932432845180751600197359592686223814389340555434715570522450626755845937868561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82469310614847548159653941888858153993244297614989313451884460922953875966827330149517431592073784368253412292986249380349686073763615221506068549753768690947291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189757742379 : Int) * (2179686613293340387311732962733909629352672136094327373942129017931453436159300705100297012274910514657189217746614141974644266653101841 : Int) * (82469310614847548159653941888858153993244297614989313451884460922953875966827330149517431592073784368253412292986249380349686073763615221506068549753768690947291 : Int) = (413612410832272681971855903906503630974171735736239001067798115839417012619750906403215211811645870165597215081418541252342677101728679705728619739 : Int) * 2388780997931 * 34523596213414653216518742988091178402542947942842258350859745389335685932432845180751600197359592686223814389340555434715570522450626755845937868561 := rfl
  have hBridge31 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogP6) = N3.frac (413612410832272681971855903906503630974171735736239001067798115839417012619750906403215211811645870165597215081418541252342677101728679705728619739) (82469310614847548159653941888858153993244297614989313451884460922953875966827330149517431592073784368253412292986249380349686073763615221506068549753768690947291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388780997931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189757742379 : Int) * (189757742379 : Int) * (5706274656076224226280761 : Int) = (36008000792774932579641 : Int) * 2388780997931 * 2388780997931 := rfl
  have hBridge36 : (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) = N3.frac (36008000792774932579641) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G003082P05LogY ^ 2) = (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogY) := pow_two q11EdgeS000G003082P05LogY
  have hBridge38 : (q11EdgeS000G003082P05LogY ^ 2) = N3.frac (36008000792774932579641) (5706274656076224226280761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5706274656076224226280761 - (36008000792774932579641 : Int) * 1) * (5706274656076224226280761 : Int) = (5670266655283449293701120 : Int) * 1 * 5706274656076224226280761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G003082P05LogY ^ 2)) = N3.frac (5670266655283449293701120) (5706274656076224226280761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82469310614847548159653941888858153993244297614989313451884460922953875966827330149517431592073784368253412292986249380349686073763615221506068549753768690947291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5706274656076224226280761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81948908920050583682771432598783337747104880583865769351781907112262280764632336979324066753968164626529474303055529119770990563978356995247082098577233380638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5670266655283449293701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (413612410832272681971855903906503630974171735736239001067798115839417012619750906403215211811645870165597215081418541252342677101728679705728619739 : Int) * 5706274656076224226280761 * (81948908920050583682771432598783337747104880583865769351781907112262280764632336979324066753968164626529474303055529119770990563978356995247082098577233380638720 : Int) = (413612410832272681971855903906503630974171735736239001067798115839417012619750906403215211811645870165597215081418541252342677101728679705728619739 : Int) * 82469310614847548159653941888858153993244297614989313451884460922953875966827330149517431592073784368253412292986249380349686073763615221506068549753768690947291 * (5670266655283449293701120 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogP6) / ((1 : Rat) - (q11EdgeS000G003082P05LogY ^ 2))) = N3.frac (413612410832272681971855903906503630974171735736239001067798115839417012619750906403215211811645870165597215081418541252342677101728679705728619739) (81948908920050583682771432598783337747104880583865769351781907112262280764632336979324066753968164626529474303055529119770990563978356995247082098577233380638720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81948908920050583682771432598783337747104880583865769351781907112262280764632336979324066753968164626529474303055529119770990563978356995247082098577233380638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40974454460025291841385716299391668873552440291932884675890953556131140382316168489662033376984082313264737151527764559885495281989178497623541049288616690319360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (413612410832272681971855903906503630974171735736239001067798115839417012619750906403215211811645870165597215081418541252342677101728679705728619739 : Int) * (40974454460025291841385716299391668873552440291932884675890953556131140382316168489662033376984082313264737151527764559885495281989178497623541049288616690319360 : Int) = (413612410832272681971855903906503630974171735736239001067798115839417012619750906403215211811645870165597215081418541252342677101728679705728619739 : Int) * 1 * 81948908920050583682771432598783337747104880583865769351781907112262280764632336979324066753968164626529474303055529119770990563978356995247082098577233380638720 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogP6) / ((1 : Rat) - (q11EdgeS000G003082P05LogY ^ 2)))) = N3.frac (413612410832272681971855903906503630974171735736239001067798115839417012619750906403215211811645870165597215081418541252342677101728679705728619739) (40974454460025291841385716299391668873552440291932884675890953556131140382316168489662033376984082313264737151527764559885495281989178497623541049288616690319360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G003082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G003082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G003082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G003082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((322317342539 : Int) * 1099511627776 - (1289269370155 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G003082P05LogUp - q11EdgeS000G003082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289269370155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289269370155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289269370155 : Int) = (1 : Int) * 1099511627776 * (1289269370155 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G003082P05LogUp - q11EdgeS000G003082P05LogDown) / q11EdgeS000G003082P05LogDown) = N3.frac (1) (1289269370155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40974454460025291841385716299391668873552440291932884675890953556131140382316168489662033376984082313264737151527764559885495281989178497623541049288616690319360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3155032993421947471786700155053158503263537902478832120043603423822097809438344973703976570027774338121384760667637871111183136713166744317012660795223485154590720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((885869187819990543844911821508589002671075487066870935568478922450362900526811163387418217957768655983157867445101504499201085009856800456 : Int) * 40974454460025291841385716299391668873552440291932884675890953556131140382316168489662033376984082313264737151527764559885495281989178497623541049288616690319360 - (413612410832272681971855903906503630974171735736239001067798115839417012619750906403215211811645870165597215081418541252342677101728679705728619739 : Int) * 5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435) * (3155032993421947471786700155053158503263537902478832120043603423822097809438344973703976570027774338121384760667637871111183136713166744317012660795223485154590720 : Int) = (502311451663840503722193927883422321645399358203810528881756225491125989695679205599386954825155635436200742042537867171415307598109149153463393643923266650651169 : Int) * 5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435 * 40974454460025291841385716299391668873552440291932884675890953556131140382316168489662033376984082313264737151527764559885495281989178497623541049288616690319360 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogP6) / ((1 : Rat) - (q11EdgeS000G003082P05LogY ^ 2))))) = N3.frac (502311451663840503722193927883422321645399358203810528881756225491125989695679205599386954825155635436200742042537867171415307598109149153463393643923266650651169) (3155032993421947471786700155053158503263537902478832120043603423822097809438344973703976570027774338121384760667637871111183136713166744317012660795223485154590720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G003082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3155032993421947471786700155053158503263537902478832120043603423822097809438344973703976570027774338121384760667637871111183136713166744317012660795223485154590720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (300887393324084040812177672868076181722978391883738719944343893415651112502893922205350548746850427448404766146434580908888162299458193237019792632601116672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((502311451663840503722193927883422321645399358203810528881756225491125989695679205599386954825155635436200742042537867171415307598109149153463393643923266650651169 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3155032993421947471786700155053158503263537902478832120043603423822097809438344973703976570027774338121384760667637871111183136713166744317012660795223485154590720) * (300887393324084040812177672868076181722978391883738719944343893415651112502893922205350548746850427448404766146434580908888162299458193237019792632601116672000000000000000000000 : Int) = (256463401377474581682374077281227739755838791496579585807897399759518767802786879983660168496231062760250621474982942877758440448022246736754275371831241945401713399193001440849 : Int) * 3155032993421947471786700155053158503263537902478832120043603423822097809438344973703976570027774338121384760667637871111183136713166744317012660795223485154590720 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogP6) / ((1 : Rat) - (q11EdgeS000G003082P05LogY ^ 2))))) + ((q11EdgeS000G003082P05LogK : Rat) * L2.lo)) = N3.frac (256463401377474581682374077281227739755838791496579585807897399759518767802786879983660168496231062760250621474982942877758440448022246736754275371831241945401713399193001440849) (300887393324084040812177672868076181722978391883738719944343893415651112502893922205350548746850427448404766146434580908888162299458193237019792632601116672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40974454460025291841385716299391668873552440291932884675890953556131140382316168489662033376984082313264737151527764559885495281989178497623541049288616690319360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (631006598684389494357340031010631700652707580495766424008720684764419561887668994740795314005554867624276952133527574222236627342633348863402532159044697030918144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((885869187819990543844911821508589002671075487066870935568478922450362900526811163387418217957768655983157867445101504499201085009856800456 : Int) * 40974454460025291841385716299391668873552440291932884675890953556131140382316168489662033376984082313264737151527764559885495281989178497623541049288616690319360 + (413612410832272681971855903906503630974171735736239001067798115839417012619750906403215211811645870165597215081418541252342677101728679705728619739 : Int) * 5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435) * (631006598684389494357340031010631700652707580495766424008720684764419561887668994740795314005554867624276952133527574222236627342633348863402532159044697030918144 : Int) = (100462290332780840006692419575289197490920191952596110265811921259458086121103695163866079292948346115763947101308673828507569210692401985147411972119589771618195 : Int) * 5564170408956245911404263865591079978820569752595163928045474299243139245129922120430116843341166449778795931685844213020576740975026416435 * 40974454460025291841385716299391668873552440291932884675890953556131140382316168489662033376984082313264737151527764559885495281989178497623541049288616690319360 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogP6) / ((1 : Rat) - (q11EdgeS000G003082P05LogY ^ 2))))) = N3.frac (100462290332780840006692419575289197490920191952596110265811921259458086121103695163866079292948346115763947101308673828507569210692401985147411972119589771618195) (631006598684389494357340031010631700652707580495766424008720684764419561887668994740795314005554867624276952133527574222236627342633348863402532159044697030918144) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (631006598684389494357340031010631700652707580495766424008720684764419561887668994740795314005554867624276952133527574222236627342633348863402532159044697030918144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289269370155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39937126499011993313755698165229854471690353195934583798020296504077187461244873084860462911743978963561832413514403431787128312824895497683704567028145381703680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((100462290332780840006692419575289197490920191952596110265811921259458086121103695163866079292948346115763947101308673828507569210692401985147411972119589771618195 : Int) * 1289269370155 + (1 : Int) * 631006598684389494357340031010631700652707580495766424008720684764419561887668994740795314005554867624276952133527574222236627342633348863402532159044697030918144) * (39937126499011993313755698165229854471690353195934583798020296504077187461244873084860462911743978963561832413514403431787128312824895497683704567028145381703680 : Int) = (6358372805903181620998631788568735268259977042184051577599780628020743868854212589896400099813126854292279794815520332791503008608455842230857853488576805236081 : Int) * 631006598684389494357340031010631700652707580495766424008720684764419561887668994740795314005554867624276952133527574222236627342633348863402532159044697030918144 * 1289269370155 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogP6) / ((1 : Rat) - (q11EdgeS000G003082P05LogY ^ 2))))) + ((q11EdgeS000G003082P05LogUp - q11EdgeS000G003082P05LogDown) / q11EdgeS000G003082P05LogDown)) = N3.frac (6358372805903181620998631788568735268259977042184051577599780628020743868854212589896400099813126854292279794815520332791503008608455842230857853488576805236081) (39937126499011993313755698165229854471690353195934583798020296504077187461244873084860462911743978963561832413514403431787128312824895497683704567028145381703680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G003082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (39937126499011993313755698165229854471690353195934583798020296504077187461244873084860462911743978963561832413514403431787128312824895497683704567028145381703680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3808701181317519503951616112254128882569346732705553417017011309058874841808783825384184161352537056308921090461197226694786864550103711861010033324064768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6358372805903181620998631788568735268259977042184051577599780628020743868854212589896400099813126854292279794815520332791503008608455842230857853488576805236081 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 39937126499011993313755698165229854471690353195934583798020296504077187461244873084860462911743978963561832413514403431787128312824895497683704567028145381703680) * (3808701181317519503951616112254128882569346732705553417017011309058874841808783825384184161352537056308921090461197226694786864550103711861010033324064768000000000000000000000 : Int) = (3246372169338152334915383038338934374991682142676530985207990115838549556900697716681221104006899531491821500265668502719636699042598210342351781194808369948872086915507775649 : Int) * 39937126499011993313755698165229854471690353195934583798020296504077187461244873084860462911743978963561832413514403431787128312824895497683704567028145381703680 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogP6) / ((1 : Rat) - (q11EdgeS000G003082P05LogY ^ 2))))) + ((q11EdgeS000G003082P05LogUp - q11EdgeS000G003082P05LogDown) / q11EdgeS000G003082P05LogDown)) + ((q11EdgeS000G003082P05LogK : Rat) * L2.hi)) = N3.frac (3246372169338152334915383038338934374991682142676530985207990115838549556900697716681221104006899531491821500265668502719636699042598210342351781194808369948872086915507775649) (3808701181317519503951616112254128882569346732705553417017011309058874841808783825384184161352537056308921090461197226694786864550103711861010033324064768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (300887393324084040812177672868076181722978391883738719944343893415651112502893922205350548746850427448404766146434580908888162299458193237019792632601116672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937176160151 : Int) * 300887393324084040812177672868076181722978391883738719944343893415651112502893922205350548746850427448404766146434580908888162299458193237019792632601116672000000000000000000000 ≤ (256463401377474581682374077281227739755838791496579585807897399759518767802786879983660168496231062760250621474982942877758440448022246736754275371831241945401713399193001440849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208004648075151460750081489025041929901730352772967583261149916310548472364403164231421385308585040151439669846269112622987103763031198802122467460618680294127099014997369421824 rfl
  have hInt114 : (256463401377474581682374077281227739755838791496579585807897399759518767802786879983660168496231062760250621474982942877758440448022246736754275371831241945401713399193001440849 : Int) * 1099511627776 < ((937176160151 : Int)+1) * 300887393324084040812177672868076181722978391883738719944343893415651112502893922205350548746850427448404766146434580908888162299458193237019792632601116672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92882745248932580062096183843034251821248039110771136683193977105102640138490757973929163438265387296965096300165468285901058536426994434897325171982436377872900985002630578175 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogP6) / ((1 : Rat) - (q11EdgeS000G003082P05LogY ^ 2))))) + ((q11EdgeS000G003082P05LogK : Rat) * L2.lo))) = N3.frac (937176160151) 1099511627776 := root129_rdn_cert (937176160151 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3808701181317519503951616112254128882569346732705553417017011309058874841808783825384184161352537056308921090461197226694786864550103711861010033324064768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937176160153 : Int)-1) * 3808701181317519503951616112254128882569346732705553417017011309058874841808783825384184161352537056308921090461197226694786864550103711861010033324064768000000000000000000000 < (3246372169338152334915383038338934374991682142676530985207990115838549556900697716681221104006899531491821500265668502719636699042598210342351781194808369948872086915507775649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2156941344324545229483250470286724338586395572812757500007165374817224359700506030402822590580357527946140207508605728560651322600044218524157072084825443680105381417004826623 rfl
  have hInt118 : (3246372169338152334915383038338934374991682142676530985207990115838549556900697716681221104006899531491821500265668502719636699042598210342351781194808369948872086915507775649 : Int) * 1099511627776 ≤ (937176160153 : Int) * 3808701181317519503951616112254128882569346732705553417017011309058874841808783825384184161352537056308921090461197226694786864550103711861010033324064768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1651759836992974274468365641967404543982951159892795917009845934241650482108277794981361570772179528362780882952591498134135541950059493336852961239239324319894618582995173376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogP6) / ((1 : Rat) - (q11EdgeS000G003082P05LogY ^ 2))))) + ((q11EdgeS000G003082P05LogUp - q11EdgeS000G003082P05LogDown) / q11EdgeS000G003082P05LogDown)) + ((q11EdgeS000G003082P05LogK : Rat) * L2.hi))) = N3.frac (937176160153) 1099511627776 := root129_rup_cert (937176160153 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G003082P05LogPositive.lo = N3.frac (937176160151) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G003082P05LogPositive.hi = N3.frac (937176160153) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937176160151 : Int) * 1099511627776 = (937176160151 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogP6) / ((1 : Rat) - (q11EdgeS000G003082P05LogY ^ 2))))) + ((q11EdgeS000G003082P05LogK : Rat) * L2.lo))) = q11EdgeS000G003082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937176160153 : Int) * 1099511627776 = (937176160153 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P05LogY * q11EdgeS000G003082P05LogP6) / ((1 : Rat) - (q11EdgeS000G003082P05LogY ^ 2))))) + ((q11EdgeS000G003082P05LogUp - q11EdgeS000G003082P05LogDown) / q11EdgeS000G003082P05LogDown)) + ((q11EdgeS000G003082P05LogK : Rat) * L2.hi))) = q11EdgeS000G003082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G003082P05LogValue : QI := ⟨((937176160151 : Rat) / 1099511627776), ((937176160153 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082P05LogValue_exact : logI q11EdgeS000G003082P05LogArgument = q11EdgeS000G003082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082P05LogArgument q11EdgeS000G003082P05LogK q11EdgeS000G003082P05LogPositive q11EdgeS000G003082P05LogValue q11EdgeS000G003082P05LogK_exact q11EdgeS000G003082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P05LogArgument = N3.frac (14657507019728668349606446644284176172628329) (6250090080265672444018767104362359006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6250090080265672444018767104362359006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250090080265672444018767104362359006249999 rfl
  have hInt7 : (0 : Int) * 6250090080265672444018767104362359006250000 < (14657507019728668349606446644284176172628329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14657507019728668349606446644284176172628328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P05LogPositive.lo = N3.frac (937176160151) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G003082P05LogPositive.hi = N3.frac (937176160153) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G003082P05LogValue.lo = N3.frac (937176160151) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G003082P05LogValue.hi = N3.frac (937176160153) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (937176160151 : Int) * 1099511627776 = (937176160151 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G003082P05LogPositive.lo = q11EdgeS000G003082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (937176160153 : Int) * 1099511627776 = (937176160153 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G003082P05LogPositive.hi = q11EdgeS000G003082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082P05AtanMagnitude : Rat := ((3828481530008877550573 : Rat) / 15368607925000000000)
def q11EdgeS000G003082P05AtanReduced : Rat := ((15368607925000000000 : Rat) / 3828481530008877550573)
def q11EdgeS000G003082P05AtanRatio : Rat := ((15368607925000000000 : Rat) / 3828481530008877550573)
def q11EdgeS000G003082P05AtanDown : Rat := ((4413750721 : Rat) / 1099511627776)
def q11EdgeS000G003082P05AtanUp : Rat := ((2206875361 : Rat) / 549755813888)
def q11EdgeS000G003082P05AtanIndex : Nat := 0
theorem q11EdgeS000G003082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082P05AtanArgument = q11EdgeS000G003082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082P05AtanArgument = N3.frac (3828481530008877550573) (15368607925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15368607925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15368607924999999999 rfl
  have hInt5 : (0 : Int) * 15368607925000000000 ≤ (3828481530008877550573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828481530008877550573 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082P05AtanMagnitude = N3.frac (3828481530008877550573) (15368607925000000000) := rfl
  have hInt8 : (15368607925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15368607925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828481530008877550573 : Int) * 15368607925000000000 = (3828481530008877550573 : Int) * 15368607925000000000 := rfl
  have hBridge11 : q11EdgeS000G003082P05AtanArgument = q11EdgeS000G003082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082P05AtanMagnitude = q11EdgeS000G003082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G003082P05AtanMagnitude = N3.frac (3828481530008877550573) (15368607925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15368607925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15368607924999999999 rfl
  have hInt5 : (1 : Int) * 15368607925000000000 < (3828481530008877550573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3813112922083877550572 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15368607925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3828481530008877550573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828481530008877550573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15368607925000000000 * (3828481530008877550573 : Int) = (15368607925000000000 : Int) * 1 * (3828481530008877550573 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082P05AtanMagnitude) = N3.frac (15368607925000000000) (3828481530008877550573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082P05AtanReduced = N3.frac (15368607925000000000) (3828481530008877550573) := rfl
  have hInt14 : (3828481530008877550573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3828481530008877550573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15368607925000000000 : Int) * 3828481530008877550573 = (15368607925000000000 : Int) * 3828481530008877550573 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082P05AtanMagnitude) = q11EdgeS000G003082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082P05AtanIndex_exact : atIdx q11EdgeS000G003082P05AtanReduced = q11EdgeS000G003082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G003082P05AtanReduced = N3.frac (15368607925000000000) (3828481530008877550573) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3828481530008877550573 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3828481530008877550572 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15368607925000000000 : Int) * 8 < (1 : Int) * 3828481530008877550573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3705532666608877550572 rfl
  have hBridge13 : q11EdgeS000G003082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082P05AtanIndex]
theorem q11EdgeS000G003082P05AtanRatio_exact : (q11EdgeS000G003082P05AtanReduced - (q11EdgeS000G003082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082P05AtanReduced * ((q11EdgeS000G003082P05AtanIndex : Rat) / 4)) = q11EdgeS000G003082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G003082P05AtanReduced = N3.frac (15368607925000000000) (3828481530008877550573) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3828481530008877550573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3828481530008877550573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15368607925000000000 : Int) * 1 - (0 : Int) * 3828481530008877550573) * (3828481530008877550573 : Int) = (15368607925000000000 : Int) * 3828481530008877550573 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082P05AtanReduced - ((q11EdgeS000G003082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (15368607925000000000) (3828481530008877550573) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3828481530008877550573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15368607925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3828481530008877550573 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082P05AtanReduced * ((q11EdgeS000G003082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082P05AtanReduced * ((q11EdgeS000G003082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3828481530008877550573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3828481530008877550573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15368607925000000000 : Int) * 1 * (3828481530008877550573 : Int) = (15368607925000000000 : Int) * 3828481530008877550573 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P05AtanReduced - ((q11EdgeS000G003082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P05AtanReduced * ((q11EdgeS000G003082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15368607925000000000) (3828481530008877550573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082P05AtanRatio = N3.frac (15368607925000000000) (3828481530008877550573) := rfl
  have hInt35 : (3828481530008877550573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3828481530008877550573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15368607925000000000 : Int) * 3828481530008877550573 = (15368607925000000000 : Int) * 3828481530008877550573 := rfl
  have hBridge38 : ((q11EdgeS000G003082P05AtanReduced - ((q11EdgeS000G003082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P05AtanReduced * ((q11EdgeS000G003082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082P05AtanDown_exact : rdn q11EdgeS000G003082P05AtanRatio = q11EdgeS000G003082P05AtanDown := by
  have hBridge1 : q11EdgeS000G003082P05AtanRatio = N3.frac (15368607925000000000) (3828481530008877550573) := rfl
  have hInt2 : 0 < (3828481530008877550573 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4413750721 : Int) * 3828481530008877550573 ≤ (15368607925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2856017299557707286867 rfl
  have hInt4 : (15368607925000000000 : Int) * 1099511627776 < ((4413750721 : Int)+1) * 3828481530008877550573 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 972464230451170263705 rfl
  have hBridge5 : (rdn q11EdgeS000G003082P05AtanRatio) = N3.frac (4413750721) 1099511627776 := root129_rdn_cert (4413750721 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4413750721 : Int) * 1099511627776 = (4413750721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082P05AtanRatio) = q11EdgeS000G003082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082P05AtanUp_exact : rup q11EdgeS000G003082P05AtanRatio = q11EdgeS000G003082P05AtanUp := by
  have hBridge1 : q11EdgeS000G003082P05AtanRatio = N3.frac (15368607925000000000) (3828481530008877550573) := rfl
  have hInt2 : 0 < (3828481530008877550573 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4413750722 : Int)-1) * 3828481530008877550573 < (15368607925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2856017299557707286866 rfl
  have hInt4 : (15368607925000000000 : Int) * 1099511627776 ≤ (4413750722 : Int) * 3828481530008877550573 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 972464230451170263706 rfl
  have hBridge5 : (rup q11EdgeS000G003082P05AtanRatio) = N3.frac (4413750722) 1099511627776 := root129_rup_cert (4413750722 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P05AtanUp = N3.frac (2206875361) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4413750722 : Int) * 549755813888 = (2206875361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082P05AtanRatio) = q11EdgeS000G003082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082P05AtanH0 : Rat := ((8947447766659910534785079166730237081003153112936358894204044222494100103308143381732757744415145678046133332143006536154693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G003082P05AtanH1 : Rat := ((2467041173500186275914427894340664995415107087926573288107161408226278362507758580754507253531351867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G003082P05AtanH2 : Rat := ((1224410922527547155669506403063513529341831721142945625872619718683391380293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G003082P05AtanH3 : Rat := ((144686848668017499704111951553653872384603531340095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G003082P05AtanH4 : Rat := ((13298008685002076769589367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G003082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P05AtanP1 : Rat := ((19481195427128019841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G003082P05AtanP2 : Rat := ((379516975269953671411125323293689665281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G003082P05AtanP3 : Rat := ((7393444363146479256827135686164342194748509617239616840321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G003082P05AtanP4 : Rat := ((144033134518054626601063512792982098409825993958075239189079641018865816808961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G003082P05AtanP5 : Rat := ((2805937641528040739656564023685981374573025159516057255996409243742553315724923045689565314595201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G003082P05AtanP6 : Rat := ((54663019550942448240391487381296415759257791384621960272397661374477514627558909948027599316356259964279419611383041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G003082P05AtanH6_exact : hsum (-q11EdgeS000G003082P05AtanDown ^ 2) 6 0 = q11EdgeS000G003082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge8 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (-19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082P05AtanH5_exact : hsum (-q11EdgeS000G003082P05AtanDown ^ 2) 5 1 = q11EdgeS000G003082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge8 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (-19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19481195427128019841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH6)) = q11EdgeS000G003082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P05AtanDown ^ 2) 5 0 q11EdgeS000G003082P05AtanH6 q11EdgeS000G003082P05AtanH5 q11EdgeS000G003082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_50568a9988a348db : q11EdgeS000G003082P05AtanH4 = N3.frac (13298008685002076769589367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanH4_exact : hsum (-q11EdgeS000G003082P05AtanDown ^ 2) 4 2 = q11EdgeS000G003082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge8 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (-19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P05AtanH4 = N3.frac (13298008685002076769589367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50568a9988a348db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19481195427128019841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-19481195427128019841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH5) = N3.frac (-19481195427128019841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-19481195427128019841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298008685002076769589367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH5)) = N3.frac (13298008685002076769589367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298008685002076769589367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298008685002076769589367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH5)) = q11EdgeS000G003082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P05AtanDown ^ 2) 4 1 q11EdgeS000G003082P05AtanH5 q11EdgeS000G003082P05AtanH4 q11EdgeS000G003082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_63d36ceeafa545dc : q11EdgeS000G003082P05AtanH3 = N3.frac (144686848668017499704111951553653872384603531340095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanH3_exact : hsum (-q11EdgeS000G003082P05AtanDown ^ 2) 3 3 = q11EdgeS000G003082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge8 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (-19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P05AtanH3 = N3.frac (144686848668017499704111951553653872384603531340095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_63d36ceeafa545dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P05AtanH4 = N3.frac (13298008685002076769589367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50568a9988a348db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-19481195427128019841 : Int) * (13298008685002076769589367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-259061105984171150406697894020937333398630647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH4) = N3.frac (-259061105984171150406697894020937333398630647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-259061105984171150406697894020937333398630647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686848668017499704111951553653872384603531340095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH4)) = N3.frac (144686848668017499704111951553653872384603531340095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686848668017499704111951553653872384603531340095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686848668017499704111951553653872384603531340095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH4)) = q11EdgeS000G003082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P05AtanDown ^ 2) 3 2 q11EdgeS000G003082P05AtanH4 q11EdgeS000G003082P05AtanH3 q11EdgeS000G003082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e2e44b86140a7b8 : q11EdgeS000G003082P05AtanH2 = N3.frac (1224410922527547155669506403063513529341831721142945625872619718683391380293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanH2_exact : hsum (-q11EdgeS000G003082P05AtanDown ^ 2) 2 4 = q11EdgeS000G003082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge8 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (-19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P05AtanH2 = N3.frac (1224410922527547155669506403063513529341831721142945625872619718683391380293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e2e44b86140a7b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P05AtanH3 = N3.frac (144686848668017499704111951553653872384603531340095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_63d36ceeafa545dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19481195427128019841 : Int) * (144686848668017499704111951553653872384603531340095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2818672774636946343752990265800425322923878371662421130675762478824895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH3) = N3.frac (-2818672774636946343752990265800425322923878371662421130675762478824895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2818672774636946343752990265800425322923878371662421130675762478824895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224410922527547155669506403063513529341831721142945625872619718683391380293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH3)) = N3.frac (1224410922527547155669506403063513529341831721142945625872619718683391380293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224410922527547155669506403063513529341831721142945625872619718683391380293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224410922527547155669506403063513529341831721142945625872619718683391380293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH3)) = q11EdgeS000G003082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P05AtanDown ^ 2) 2 3 q11EdgeS000G003082P05AtanH3 q11EdgeS000G003082P05AtanH2 q11EdgeS000G003082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e84f8066f2ccdd1 : q11EdgeS000G003082P05AtanH1 = N3.frac (2467041173500186275914427894340664995415107087926573288107161408226278362507758580754507253531351867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanH1_exact : hsum (-q11EdgeS000G003082P05AtanDown ^ 2) 1 5 = q11EdgeS000G003082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge8 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (-19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P05AtanH1 = N3.frac (2467041173500186275914427894340664995415107087926573288107161408226278362507758580754507253531351867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e84f8066f2ccdd1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P05AtanH2 = N3.frac (1224410922527547155669506403063513529341831721142945625872619718683391380293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e2e44b86140a7b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19481195427128019841 : Int) * (1224410922527547155669506403063513529341831721142945625872619718683391380293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-23852988464869251822176285167696951016635395360661181671648808385420768881254522013956880393413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH2) = N3.frac (-23852988464869251822176285167696951016635395360661181671648808385420768881254522013956880393413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-23852988464869251822176285167696951016635395360661181671648808385420768881254522013956880393413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467041173500186275914427894340664995415107087926573288107161408226278362507758580754507253531351867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH2)) = N3.frac (2467041173500186275914427894340664995415107087926573288107161408226278362507758580754507253531351867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467041173500186275914427894340664995415107087926573288107161408226278362507758580754507253531351867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467041173500186275914427894340664995415107087926573288107161408226278362507758580754507253531351867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH2)) = q11EdgeS000G003082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P05AtanDown ^ 2) 1 4 q11EdgeS000G003082P05AtanH2 q11EdgeS000G003082P05AtanH1 q11EdgeS000G003082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_027e8c88b21e2182 : q11EdgeS000G003082P05AtanH0 = N3.frac (8947447766659910534785079166730237081003153112936358894204044222494100103308143381732757744415145678046133332143006536154693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanH0_exact : hsum (-q11EdgeS000G003082P05AtanDown ^ 2) 0 6 = q11EdgeS000G003082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge8 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (-19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P05AtanH0 = N3.frac (8947447766659910534785079166730237081003153112936358894204044222494100103308143381732757744415145678046133332143006536154693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_027e8c88b21e2182
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P05AtanH1 = N3.frac (2467041173500186275914427894340664995415107087926573288107161408226278362507758580754507253531351867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e84f8066f2ccdd1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19481195427128019841 : Int) * (2467041173500186275914427894340664995415107087926573288107161408226278362507758580754507253531351867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-48060911227728372680764260199063549277459216900577754190447919243906980211357658963404700531907879271158742563528393147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH1) = N3.frac (-48060911227728372680764260199063549277459216900577754190447919243906980211357658963404700531907879271158742563528393147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-48060911227728372680764260199063549277459216900577754190447919243906980211357658963404700531907879271158742563528393147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947447766659910534785079166730237081003153112936358894204044222494100103308143381732757744415145678046133332143006536154693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH1)) = N3.frac (8947447766659910534785079166730237081003153112936358894204044222494100103308143381732757744415145678046133332143006536154693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947447766659910534785079166730237081003153112936358894204044222494100103308143381732757744415145678046133332143006536154693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947447766659910534785079166730237081003153112936358894204044222494100103308143381732757744415145678046133332143006536154693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P05AtanDown ^ 2)) * q11EdgeS000G003082P05AtanH1)) = q11EdgeS000G003082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P05AtanDown ^ 2) 0 5 q11EdgeS000G003082P05AtanH1 q11EdgeS000G003082P05AtanH0 q11EdgeS000G003082P05AtanH1_exact hBridge33
theorem q11EdgeS000G003082P05AtanP0_exact : (q11EdgeS000G003082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G003082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1ed8ce1a0eff7ccd : q11EdgeS000G003082P05AtanP1 = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanP1_exact : (q11EdgeS000G003082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G003082P05AtanP1 = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ed8ce1a0eff7ccd
  have hBridge2 : q11EdgeS000G003082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge10 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19481195427128019841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P05AtanP0 * (q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19481195427128019841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (19481195427128019841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P05AtanP0 * (q11EdgeS000G003082P05AtanDown ^ 2)) = q11EdgeS000G003082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P05AtanDown ^ 2) 0 q11EdgeS000G003082P05AtanP0 q11EdgeS000G003082P05AtanP1 q11EdgeS000G003082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_da50f49f34ad7f1c : q11EdgeS000G003082P05AtanP2 = N3.frac (379516975269953671411125323293689665281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanP2_exact : (q11EdgeS000G003082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G003082P05AtanP2 = N3.frac (379516975269953671411125323293689665281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da50f49f34ad7f1c
  have hBridge2 : q11EdgeS000G003082P05AtanP1 = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ed8ce1a0eff7ccd
  have hBridge3 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge10 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19481195427128019841 : Int) * (19481195427128019841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (379516975269953671411125323293689665281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P05AtanP1 * (q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (379516975269953671411125323293689665281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379516975269953671411125323293689665281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (379516975269953671411125323293689665281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P05AtanP1 * (q11EdgeS000G003082P05AtanDown ^ 2)) = q11EdgeS000G003082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P05AtanDown ^ 2) 1 q11EdgeS000G003082P05AtanP1 q11EdgeS000G003082P05AtanP2 q11EdgeS000G003082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_19a24032cbc5d0d8 : q11EdgeS000G003082P05AtanP3 = N3.frac (7393444363146479256827135686164342194748509617239616840321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanP3_exact : (q11EdgeS000G003082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G003082P05AtanP3 = N3.frac (7393444363146479256827135686164342194748509617239616840321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19a24032cbc5d0d8
  have hBridge2 : q11EdgeS000G003082P05AtanP2 = N3.frac (379516975269953671411125323293689665281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_da50f49f34ad7f1c
  have hBridge3 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge10 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (379516975269953671411125323293689665281 : Int) * (19481195427128019841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7393444363146479256827135686164342194748509617239616840321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P05AtanP2 * (q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (7393444363146479256827135686164342194748509617239616840321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7393444363146479256827135686164342194748509617239616840321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7393444363146479256827135686164342194748509617239616840321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P05AtanP2 * (q11EdgeS000G003082P05AtanDown ^ 2)) = q11EdgeS000G003082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P05AtanDown ^ 2) 2 q11EdgeS000G003082P05AtanP2 q11EdgeS000G003082P05AtanP3 q11EdgeS000G003082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7654b39eb4f1259b : q11EdgeS000G003082P05AtanP4 = N3.frac (144033134518054626601063512792982098409825993958075239189079641018865816808961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanP4_exact : (q11EdgeS000G003082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G003082P05AtanP4 = N3.frac (144033134518054626601063512792982098409825993958075239189079641018865816808961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7654b39eb4f1259b
  have hBridge2 : q11EdgeS000G003082P05AtanP3 = N3.frac (7393444363146479256827135686164342194748509617239616840321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19a24032cbc5d0d8
  have hBridge3 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge10 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7393444363146479256827135686164342194748509617239616840321 : Int) * (19481195427128019841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (144033134518054626601063512792982098409825993958075239189079641018865816808961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P05AtanP3 * (q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (144033134518054626601063512792982098409825993958075239189079641018865816808961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144033134518054626601063512792982098409825993958075239189079641018865816808961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (144033134518054626601063512792982098409825993958075239189079641018865816808961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P05AtanP3 * (q11EdgeS000G003082P05AtanDown ^ 2)) = q11EdgeS000G003082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P05AtanDown ^ 2) 3 q11EdgeS000G003082P05AtanP3 q11EdgeS000G003082P05AtanP4 q11EdgeS000G003082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_99831aec46812327 : q11EdgeS000G003082P05AtanP5 = N3.frac (2805937641528040739656564023685981374573025159516057255996409243742553315724923045689565314595201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanP5_exact : (q11EdgeS000G003082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G003082P05AtanP5 = N3.frac (2805937641528040739656564023685981374573025159516057255996409243742553315724923045689565314595201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99831aec46812327
  have hBridge2 : q11EdgeS000G003082P05AtanP4 = N3.frac (144033134518054626601063512792982098409825993958075239189079641018865816808961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7654b39eb4f1259b
  have hBridge3 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge10 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144033134518054626601063512792982098409825993958075239189079641018865816808961 : Int) * (19481195427128019841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2805937641528040739656564023685981374573025159516057255996409243742553315724923045689565314595201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P05AtanP4 * (q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (2805937641528040739656564023685981374573025159516057255996409243742553315724923045689565314595201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2805937641528040739656564023685981374573025159516057255996409243742553315724923045689565314595201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2805937641528040739656564023685981374573025159516057255996409243742553315724923045689565314595201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P05AtanP4 * (q11EdgeS000G003082P05AtanDown ^ 2)) = q11EdgeS000G003082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P05AtanDown ^ 2) 4 q11EdgeS000G003082P05AtanP4 q11EdgeS000G003082P05AtanP5 q11EdgeS000G003082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_05c653dd0e9bdba4 : q11EdgeS000G003082P05AtanP6 = N3.frac (54663019550942448240391487381296415759257791384621960272397661374477514627558909948027599316356259964279419611383041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanP6_exact : (q11EdgeS000G003082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G003082P05AtanP6 = N3.frac (54663019550942448240391487381296415759257791384621960272397661374477514627558909948027599316356259964279419611383041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_05c653dd0e9bdba4
  have hBridge2 : q11EdgeS000G003082P05AtanP5 = N3.frac (2805937641528040739656564023685981374573025159516057255996409243742553315724923045689565314595201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99831aec46812327
  have hBridge3 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4413750721 : Int) * (4413750721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (19481195427128019841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P05AtanDown ^ 2) = (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanDown) := pow_two q11EdgeS000G003082P05AtanDown
  have hBridge10 : (q11EdgeS000G003082P05AtanDown ^ 2) = N3.frac (19481195427128019841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2805937641528040739656564023685981374573025159516057255996409243742553315724923045689565314595201 : Int) * (19481195427128019841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (54663019550942448240391487381296415759257791384621960272397661374477514627558909948027599316356259964279419611383041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P05AtanP5 * (q11EdgeS000G003082P05AtanDown ^ 2)) = N3.frac (54663019550942448240391487381296415759257791384621960272397661374477514627558909948027599316356259964279419611383041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54663019550942448240391487381296415759257791384621960272397661374477514627558909948027599316356259964279419611383041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (54663019550942448240391487381296415759257791384621960272397661374477514627558909948027599316356259964279419611383041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P05AtanP5 * (q11EdgeS000G003082P05AtanDown ^ 2)) = q11EdgeS000G003082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P05AtanDown ^ 2) 5 q11EdgeS000G003082P05AtanP5 q11EdgeS000G003082P05AtanP6 q11EdgeS000G003082P05AtanP5_exact hBridge19
def q11EdgeS000G003082P05AtanSeries : QI := ⟨((620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199 : Rat) / (45045 * 2 ^ 520)), ((620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082P05AtanShifted : QI := ⟨((620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199 : Rat) / (45045 * 2 ^ 520)), ((620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082P05AtanPositive : QI := ⟨((4620436548657360422862231918434544738510876848956810593518380962197732565315204552625570137784791034969533331529486851286546538262479884296219273241056838013041294706927249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4620436548660042520568493474994407148627304855979976338136982675802939162352463839003235445646907268918656017521511965455583156979349320371954107921686471437361391538457499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G003082P05AtanValue : QI := ⟨((1722695099165 : Rat) / 1099511627776), ((1722695099167 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8641b0327caa38f5 : q11EdgeS000G003082P05AtanSeries.lo = N3.frac (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09cf935f60464490 : q11EdgeS000G003082P05AtanSeries.hi = N3.frac (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanSeries_exact : atser q11EdgeS000G003082P05AtanRatio = q11EdgeS000G003082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082P05AtanRatio q11EdgeS000G003082P05AtanDown q11EdgeS000G003082P05AtanUp q11EdgeS000G003082P05AtanH0 q11EdgeS000G003082P05AtanP6 q11EdgeS000G003082P05AtanSeries
    q11EdgeS000G003082P05AtanDown_exact q11EdgeS000G003082P05AtanUp_exact q11EdgeS000G003082P05AtanH0_exact q11EdgeS000G003082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P05AtanDown = N3.frac (4413750721) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P05AtanUp = N3.frac (2206875361) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G003082P05AtanH0 = N3.frac (8947447766659910534785079166730237081003153112936358894204044222494100103308143381732757744415145678046133332143006536154693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_027e8c88b21e2182
  have hBridge7 : q11EdgeS000G003082P05AtanP6 = N3.frac (54663019550942448240391487381296415759257791384621960272397661374477514627558909948027599316356259964279419611383041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_05c653dd0e9bdba4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4413750721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4413750721 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4413750721 : Int) * (8947447766659910534785079166730237081003153112936358894204044222494100103308143381732757744415145678046133332143006536154693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (39491804031205019884703138752197663128778602455496248496407862908149218749222492336294337723730682959796154866008327574060488796283653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanH0) = N3.frac (39491804031205019884703138752197663128778602455496248496407862908149218749222492336294337723730682959796154866008327574060488796283653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4413750721 : Int) * (54663019550942448240391487381296415759257791384621960272397661374477514627558909948027599316356259964279419611383041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (241268941955009327150533108751459456972139839148742765464728534290313981185676185253080889010466549510201722555203437020922561 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanP6) = N3.frac (241268941955009327150533108751459456972139839148742765464728534290313981185676185253080889010466549510201722555203437020922561) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (241268941955009327150533108751459456972139839148742765464728534290313981185676185253080889010466549510201722555203437020922561 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (241268941955009327150533108751459456972139839148742765464728534290313981185676185253080889010466549510201722555203437020922561 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanP6) / (13 : Rat)) = N3.frac (241268941955009327150533108751459456972139839148742765464728534290313981185676185253080889010466549510201722555203437020922561) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((39491804031205019884703138752197663128778602455496248496407862908149218749222492336294337723730682959796154866008327574060488796283653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (241268941955009327150533108751459456972139839148742765464728534290313981185676185253080889010466549510201722555203437020922561 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanH0) - ((q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanP6) / (13 : Rat))) = N3.frac (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((39491804031205019884703138752197663128778602455496248496407862908149218749222492336294337723730682959796154866008327574060488796283653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (241268941955009327150533108751459456972139839148742765464728534290313981185676185253080889010466549510201722555203437020922561 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (620654600234302986824986844042237290077276108185561374844556993367730205019655882186587919903999392101772267041193430398550191714809604881897874350138846905929 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanH0) + ((q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanP6) / (13 : Rat))) = N3.frac (620654600234302986824986844042237290077276108185561374844556993367730205019655882186587919903999392101772267041193430398550191714809604881897874350138846905929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2206875361 : Int) * 1099511627776 - (4413750721 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G003082P05AtanUp - q11EdgeS000G003082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((620654600234302986824986844042237290077276108185561374844556993367730205019655882186587919903999392101772267041193430398550191714809604881897874350138846905929 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanH0) + ((q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P05AtanUp - q11EdgeS000G003082P05AtanDown)) = N3.frac (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082P05AtanSeries.lo = N3.frac (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8641b0327caa38f5
  have hBridge52 : q11EdgeS000G003082P05AtanSeries.hi = N3.frac (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09cf935f60464490
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanH0) - ((q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanP6) / (13 : Rat))) = q11EdgeS000G003082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanH0) + ((q11EdgeS000G003082P05AtanDown * q11EdgeS000G003082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P05AtanUp - q11EdgeS000G003082P05AtanDown)) = q11EdgeS000G003082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_96dd550eddd361e5 : q11EdgeS000G003082P05AtanShifted.lo = N3.frac (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7ceba6c88b3a224 : q11EdgeS000G003082P05AtanShifted.hi = N3.frac (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanShifted_exact : atanS q11EdgeS000G003082P05AtanReduced = q11EdgeS000G003082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082P05AtanReduced q11EdgeS000G003082P05AtanRatio q11EdgeS000G003082P05AtanIndex q11EdgeS000G003082P05AtanSeries q11EdgeS000G003082P05AtanShifted
    q11EdgeS000G003082P05AtanIndex_exact q11EdgeS000G003082P05AtanRatio_exact q11EdgeS000G003082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P05AtanSeries.lo = N3.frac (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8641b0327caa38f5
  have hBridge5 : q11EdgeS000G003082P05AtanSeries.hi = N3.frac (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09cf935f60464490
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082P05AtanSeries.lo) = N3.frac (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082P05AtanSeries.hi) = N3.frac (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082P05AtanShifted.lo = N3.frac (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96dd550eddd361e5
  have hBridge17 : q11EdgeS000G003082P05AtanShifted.hi = N3.frac (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7ceba6c88b3a224
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082P05AtanSeries.lo) = q11EdgeS000G003082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082P05AtanSeries.hi) = q11EdgeS000G003082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_53f12c3df5af6215 : q11EdgeS000G003082P05AtanPositive.lo = N3.frac (4620436548657360422862231918434544738510876848956810593518380962197732565315204552625570137784791034969533331529486851286546538262479884296219273241056838013041294706927249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c306d7fead1ec6b : q11EdgeS000G003082P05AtanPositive.hi = N3.frac (4620436548660042520568493474994407148627304855979976338136982675802939162352463839003235445646907268918656017521511965455583156979349320371954107921686471437361391538457499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P05AtanPositive_exact : atanP q11EdgeS000G003082P05AtanMagnitude = q11EdgeS000G003082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082P05AtanMagnitude q11EdgeS000G003082P05AtanReduced q11EdgeS000G003082P05AtanShifted q11EdgeS000G003082P05AtanPositive
    q11EdgeS000G003082P05AtanReduced_exact q11EdgeS000G003082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P05AtanMagnitude = N3.frac (3828481530008877550573) (15368607925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15368607925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15368607924999999999 rfl
  have hInt7 : (1 : Int) * 15368607925000000000 < (3828481530008877550573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3813112922083877550572 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082P05AtanShifted.lo = N3.frac (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96dd550eddd361e5
  have hBridge24 : q11EdgeS000G003082P05AtanShifted.hi = N3.frac (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7ceba6c88b3a224
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (620654600374922150273970714104821337293309284428006978180900618858180930265980752161724262262318580514267262882087834510913953043135058946371415161760687883849 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4620436548657360422862231918434544738510876848956810593518380962197732565315204552625570137784791034969533331529486851286546538262479884296219273241056838013041294706927249307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P05AtanShifted.hi) = N3.frac (4620436548657360422862231918434544738510876848956810593518380962197732565315204552625570137784791034969533331529486851286546538262479884296219273241056838013041294706927249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (620654600234302986824986844040565296309527893548408180400909379330913275934355094821917351161367516212155531077389579837707658526703906944590314531583853558199 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4620436548660042520568493474994407148627304855979976338136982675802939162352463839003235445646907268918656017521511965455583156979349320371954107921686471437361391538457499749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P05AtanShifted.lo) = N3.frac (4620436548660042520568493474994407148627304855979976338136982675802939162352463839003235445646907268918656017521511965455583156979349320371954107921686471437361391538457499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082P05AtanPositive.lo = N3.frac (4620436548657360422862231918434544738510876848956810593518380962197732565315204552625570137784791034969533331529486851286546538262479884296219273241056838013041294706927249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53f12c3df5af6215
  have hBridge46 : q11EdgeS000G003082P05AtanPositive.hi = N3.frac (4620436548660042520568493474994407148627304855979976338136982675802939162352463839003235445646907268918656017521511965455583156979349320371954107921686471437361391538457499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c306d7fead1ec6b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4620436548657360422862231918434544738510876848956810593518380962197732565315204552625570137784791034969533331529486851286546538262479884296219273241056838013041294706927249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4620436548657360422862231918434544738510876848956810593518380962197732565315204552625570137784791034969533331529486851286546538262479884296219273241056838013041294706927249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P05AtanShifted.hi) = q11EdgeS000G003082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4620436548660042520568493474994407148627304855979976338136982675802939162352463839003235445646907268918656017521511965455583156979349320371954107921686471437361391538457499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4620436548660042520568493474994407148627304855979976338136982675802939162352463839003235445646907268918656017521511965455583156979349320371954107921686471437361391538457499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P05AtanShifted.lo) = q11EdgeS000G003082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082P05AtanValue_exact : atanI q11EdgeS000G003082P05AtanArgument = q11EdgeS000G003082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082P05AtanArgument q11EdgeS000G003082P05AtanMagnitude q11EdgeS000G003082P05AtanPositive q11EdgeS000G003082P05AtanValue
    q11EdgeS000G003082P05AtanMagnitude_exact q11EdgeS000G003082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P05AtanArgument = N3.frac (3828481530008877550573) (15368607925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15368607925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15368607924999999999 rfl
  have hInt7 : (0 : Int) * 15368607925000000000 ≤ (3828481530008877550573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828481530008877550573 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P05AtanPositive.lo = N3.frac (4620436548657360422862231918434544738510876848956810593518380962197732565315204552625570137784791034969533331529486851286546538262479884296219273241056838013041294706927249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53f12c3df5af6215
  have hBridge10 : q11EdgeS000G003082P05AtanPositive.hi = N3.frac (4620436548660042520568493474994407148627304855979976338136982675802939162352463839003235445646907268918656017521511965455583156979349320371954107921686471437361391538457499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c306d7fead1ec6b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722695099165 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4620436548657360422862231918434544738510876848956810593518380962197732565315204552625570137784791034969533331529486851286546538262479884296219273241056838013041294706927249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8528744115021131279120969851143024092789765179606871230438425746505787463222320816275933412900522187011751780410872593261071833426400912935975782227523520112748749737951232 rfl
  have hInt13 : (4620436548657360422862231918434544738510876848956810593518380962197732565315204552625570137784791034969533331529486851286546538262479884296219273241056838013041294706927249307 : Int) * 1099511627776 < ((1722695099165 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2940468854538613079415761628020841052139183054100590197615058767771301149717748985678062092763506532990222061950107995378942754588761749688807694723041314879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G003082P05AtanPositive.lo) = N3.frac (1722695099165) 1099511627776 := root129_rdn_cert (1722695099165 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722695099167 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4620436548660042520568493474994407148627304855979976338136982675802939162352463839003235445646907268918656017521511965455583156979349320371954107921686471437361391538457499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8528760327306881330047705687406628617344952141292217468612169439355737161176352321528860751210709230624572719586267757239375905623945356537648233325258425878453218101428223 rfl
  have hInt17 : (4620436548660042520568493474994407148627304855979976338136982675802939162352463839003235445646907268918656017521511965455583156979349320371954107921686471437361391538457499749 : Int) * 1099511627776 ≤ (1722695099167 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2940468838326327329364834892184577447614627867138904851376885024078451200019794954172809165425196345946609241010932600214964450516564205245206022271943579974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G003082P05AtanPositive.hi) = N3.frac (1722695099167) 1099511627776 := root129_rup_cert (1722695099167 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082P05AtanValue.lo = N3.frac (1722695099165) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G003082P05AtanValue.hi = N3.frac (1722695099167) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722695099165 : Int) * 1099511627776 = (1722695099165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082P05AtanPositive.lo) = q11EdgeS000G003082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722695099167 : Int) * 1099511627776 = (1722695099167 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082P05AtanPositive.hi) = q11EdgeS000G003082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082P05 : EV := ⟨⟨((-477797301537 : Rat) / 549755813888), ((-14931165673 : Rat) / 17179869184)⟩, ⟨((937176160151 : Rat) / 2199023255552), ((937176160153 : Rat) / 2199023255552)⟩, ⟨((1722695099165 : Rat) / 1099511627776), ((1722695099167 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G003082P05AtU_exact : edge q11EdgeS000G003082P05U q11EdgeS000G003082Y = q11EdgeS000G003082P05 := by
  refine q11Edge082_exact q11EdgeS000G003082P05U q11EdgeS000G003082Y q11EdgeS000G003082P05LogArgument q11EdgeS000G003082P05AtanArgument q11EdgeS000G003082P05LogValue q11EdgeS000G003082P05AtanValue q11EdgeS000G003082P05
    q11EdgeS000G003082P05LogArgument_exact q11EdgeS000G003082P05AtanArgument_exact q11EdgeS000G003082P05LogValue_exact q11EdgeS000G003082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P05U = N3.frac (3828481530008877550573) (2500018015988219322500) := rfl
  have hBridge5 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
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
  have hInt17 : 0 < (2500018015988219322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500018015988219322499 rfl
  have hInt18 : (0 : Int) * 2500018015988219322500 ≤ (3828481530008877550573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828481530008877550573 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082P05LogValue.lo = N3.frac (937176160151) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G003082P05LogValue.hi = N3.frac (937176160153) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (937176160151 : Int) * (2199023255552 : Int) = (937176160151 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.lo) = N3.frac (937176160151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (937176160153 : Int) * (2199023255552 : Int) = (937176160153 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.hi) = N3.frac (937176160153) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082P05AtanValue.lo = N3.frac (1722695099165) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G003082P05AtanValue.hi = N3.frac (1722695099167) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((937176160151 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261847095401 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1261847095401) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497597756457066041043341803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3828481530008877550573 : Int) * (-1261847095401 : Int) * (5497597756457066041043341803520000 : Int) = (-4830958298438078554934815533214773 : Int) * 2500018015988219322500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4830958298438078554934815533214773) (5497597756457066041043341803520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (1722695099165 : Int) * (8589996494464165689130221568 : Int) = (82735704854330874633203125 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082P05AtanValue.lo) = N3.frac (82735704854330874633203125) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497597756457066041043341803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497597756457066041043341803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4830958298438078554934815533214773 : Int) * 8589996494464165689130221568 + (82735704854330874633203125 : Int) * 5497597756457066041043341803520000) * (5497597756457066041043341803520000 : Int) = (-4778007447331306795169565533214773 : Int) * 5497597756457066041043341803520000 * 8589996494464165689130221568 := rfl
  have hBridge57 : ((q11EdgeS000G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P05AtanValue.lo)) = N3.frac (-4778007447331306795169565533214773) (5497597756457066041043341803520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((937176160153 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261847095399 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1261847095399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500018015988219322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497597756457066041043341803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3828481530008877550573 : Int) * (-1261847095399 : Int) * (5497597756457066041043341803520000 : Int) = (-4830958298430421591874797778113627 : Int) * 2500018015988219322500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4830958298430421591874797778113627) (5497597756457066041043341803520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (1722695099167 : Int) * (8589996494464165689130221568 : Int) = (82735704854426928432734375 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082P05AtanValue.hi) = N3.frac (82735704854426928432734375) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497597756457066041043341803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497597756457066041043341803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4830958298430421591874797778113627 : Int) * 8589996494464165689130221568 + (82735704854426928432734375 : Int) * 5497597756457066041043341803520000) * (5497597756457066041043341803520000 : Int) = (-4778007447323588357677847778113627 : Int) * 5497597756457066041043341803520000 * 8589996494464165689130221568 := rfl
  have hBridge77 : ((q11EdgeS000G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P05AtanValue.hi)) = N3.frac (-4778007447323588357677847778113627) (5497597756457066041043341803520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497597756457066041043341803520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-955594603074 : Int) * 5497597756457066041043341803520000 ≤ (-4778007447331306795169565533214773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1007222491277990205525240580145152 rfl
  have hInt80 : (-4778007447331306795169565533214773 : Int) * 1099511627776 < ((-955594603074 : Int)+1) * 5497597756457066041043341803520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4490375265179075835518101223374847 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P05AtanValue.lo))) = N3.frac (-955594603074) 1099511627776 := root129_rdn_cert (-955594603074 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497597756457066041043341803520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-955594603072 : Int)-1) * 5497597756457066041043341803520000 < (-4778007447323588357677847778113627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3996136505226819594103464759656447 rfl
  have hInt84 : (-4778007447323588357677847778113627 : Int) * 1099511627776 ≤ (-955594603072 : Int) * 5497597756457066041043341803520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1501461251230246446939877043863552 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P05AtanValue.hi))) = N3.frac (-955594603072) 1099511627776 := root129_rup_cert (-955594603072 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082P05.g.lo = N3.frac (-477797301537) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-955594603074 : Int) * 549755813888 = (-477797301537 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P05AtanValue.lo))) = q11EdgeS000G003082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082P05.g.hi = N3.frac (-14931165673) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-955594603072 : Int) * 17179869184 = (-14931165673 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P05AtanValue.hi))) = q11EdgeS000G003082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082P05.l.lo = N3.frac (937176160151) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937176160151 : Int) * 2199023255552 = (937176160151 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.lo) = q11EdgeS000G003082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082P05.l.hi = N3.frac (937176160153) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (937176160153 : Int) * 2199023255552 = (937176160153 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P05LogValue.hi) = q11EdgeS000G003082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082P05.a.lo = N3.frac (1722695099165) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722695099165 : Int) * 1099511627776 = (1722695099165 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G003082P05AtanValue.lo = q11EdgeS000G003082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082P05.a.hi = N3.frac (1722695099167) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722695099167 : Int) * 1099511627776 = (1722695099167 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G003082P05AtanValue.hi = q11EdgeS000G003082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082P05_exact : edge (q11EdgeS000G003082X - pinnedEdge 5) q11EdgeS000G003082Y = q11EdgeS000G003082P05 := by
  rw [q11EdgeS000G003082P05U_exact]
  exact q11EdgeS000G003082P05AtU_exact

end Li2Lean.P0.Q11Data
end
