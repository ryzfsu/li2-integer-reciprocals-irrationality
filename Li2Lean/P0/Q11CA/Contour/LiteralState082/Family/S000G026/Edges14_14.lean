/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G026.Coordinates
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
def q11EdgeS000G026082E0U : Rat := ((481267586588417798369 : Rat) / 200082645882704405000)
def q11EdgeS000G026082E0LogArgument : Rat := ((231705170555338257159302239905421139060161 : Rat) / 40033065183423689990269516606404025000000)
def q11EdgeS000G026082E0AtanArgument : Rat := ((481267586588417798369 : Rat) / 9310244610000000000)
theorem q11EdgeS000G026082E0U_exact : q11EdgeS000G026082X = q11EdgeS000G026082E0U := by
  have hBridge1 : q11EdgeS000G026082X = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082E0U = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481267586588417798369 : Int) * 200082645882704405000 = (481267586588417798369 : Int) * 200082645882704405000 := rfl
  have hBridge6 : q11EdgeS000G026082X = q11EdgeS000G026082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G026082E0LogArgument_exact : q11EdgeS000G026082E0U ^ 2 + q11EdgeS000G026082Y ^ 2 = q11EdgeS000G026082E0LogArgument := by
  have hBridge1 : q11EdgeS000G026082E0U = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hInt2 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481267586588417798369 : Int) * (481267586588417798369 : Int) * (40033065183423689990269516606404025000000 : Int) = (231618489900640223107202239905421139060161 : Int) * 200082645882704405000 * 200082645882704405000 := rfl
  have hBridge6 : (q11EdgeS000G026082E0U * q11EdgeS000G026082E0U) = N3.frac (231618489900640223107202239905421139060161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0U ^ 2) = (q11EdgeS000G026082E0U * q11EdgeS000G026082E0U) := pow_two q11EdgeS000G026082E0U
  have hBridge8 : (q11EdgeS000G026082E0U ^ 2) = N3.frac (231618489900640223107202239905421139060161) (40033065183423689990269516606404025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt10 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1862048922000000 : Int) * (1862048922000000 : Int) * (1601322607336947599610780664256161 : Int) = (3467226187921362084000000000000 : Int) * 40016529176540881 * 40016529176540881 := rfl
  have hBridge14 : (q11EdgeS000G026082Y * q11EdgeS000G026082Y) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G026082Y ^ 2) = (q11EdgeS000G026082Y * q11EdgeS000G026082Y) := pow_two q11EdgeS000G026082Y
  have hBridge16 : (q11EdgeS000G026082Y ^ 2) = N3.frac (3467226187921362084000000000000) (1601322607336947599610780664256161) := hBridge15.trans hBridge14
  have hInt17 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1601322607336947599610780664256161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((231618489900640223107202239905421139060161 : Int) * 1601322607336947599610780664256161 + (3467226187921362084000000000000 : Int) * 40033065183423689990269516606404025000000) * (40033065183423689990269516606404025000000 : Int) = (231705170555338257159302239905421139060161 : Int) * 40033065183423689990269516606404025000000 * 1601322607336947599610780664256161 := rfl
  have hBridge21 : ((q11EdgeS000G026082E0U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = N3.frac (231705170555338257159302239905421139060161) (40033065183423689990269516606404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G026082E0LogArgument = N3.frac (231705170555338257159302239905421139060161) (40033065183423689990269516606404025000000) := rfl
  have hInt23 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231705170555338257159302239905421139060161 : Int) * 40033065183423689990269516606404025000000 = (231705170555338257159302239905421139060161 : Int) * 40033065183423689990269516606404025000000 := rfl
  have hBridge26 : ((q11EdgeS000G026082E0U ^ 2) + (q11EdgeS000G026082Y ^ 2)) = q11EdgeS000G026082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G026082E0AtanArgument_exact : q11EdgeS000G026082E0U / q11EdgeS000G026082Y = q11EdgeS000G026082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G026082E0U = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge2 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
  have hInt3 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1862048922000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (481267586588417798369 : Int) * 40016529176540881 * (9310244610000000000 : Int) = (481267586588417798369 : Int) * 200082645882704405000 * (1862048922000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G026082E0U / q11EdgeS000G026082Y) = N3.frac (481267586588417798369) (9310244610000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G026082E0AtanArgument = N3.frac (481267586588417798369) (9310244610000000000) := rfl
  have hInt10 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (481267586588417798369 : Int) * 9310244610000000000 = (481267586588417798369 : Int) * 9310244610000000000 := rfl
  have hBridge13 : (q11EdgeS000G026082E0U / q11EdgeS000G026082Y) = q11EdgeS000G026082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G026082E0LogK : Int := 3
def q11EdgeS000G026082E0LogDown : Rat := ((198868835107 : Rat) / 274877906944)
def q11EdgeS000G026082E0LogUp : Rat := ((795475340429 : Rat) / 1099511627776)
def q11EdgeS000G026082E0LogY : Rat := ((-76009071837 : Rat) / 473746742051)
theorem q11EdgeS000G026082E0LogK_exact : logRed q11EdgeS000G026082E0LogArgument = q11EdgeS000G026082E0LogK := by
  have hBridge1 : q11EdgeS000G026082E0LogArgument = N3.frac (231705170555338257159302239905421139060161) (40033065183423689990269516606404025000000) := rfl
  have hInt2 : (40033065183423689990269516606404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15682172195765864669599511157018058170559 : Int) * 231705170555338257159302239905421139060161 + (90765979738235935718785439636935216113452 : Int) * 40033065183423689990269516606404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G026082E0LogArgument.num = (231705170555338257159302239905421139060161 : Int) ∧ q11EdgeS000G026082E0LogArgument.den = (40033065183423689990269516606404025000000 : Nat) := N3.canonical hInt2 (-15682172195765864669599511157018058170559) (90765979738235935718785439636935216113452) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 231705170555338257159302239905421139060161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (231705170555338257159302239905421139060161 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 231705170555338257159302239905421139060161 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40033065183423689990269516606404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40033065183423689990269516606404025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40033065183423689990269516606404025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (320264521467389519922156132851232200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231705170555338257159302239905421139060161 : Int) * 1 * (320264521467389519922156132851232200000000 : Int) = (231705170555338257159302239905421139060161 : Int) * 40033065183423689990269516606404025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G026082E0LogArgument / pow2z (3 : Int)) = N3.frac (231705170555338257159302239905421139060161) (320264521467389519922156132851232200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (320264521467389519922156132851232200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320264521467389519922156132851232199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (231705170555338257159302239905421139060161 : Int) * 3 ≤ (4 : Int) * 320264521467389519922156132851232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585942574203543308210717811688665382819517 rfl
  have hBridge42 : (q11EdgeS000G026082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (320264521467389519922156132851232200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320264521467389519922156132851232199999999 rfl
  have hInt45 : (2 : Int) * 320264521467389519922156132851232200000000 ≤ (231705170555338257159302239905421139060161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54586468731235731633594454013799017180483 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G026082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G026082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G026082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 231705170555338257159302239905421139060161 : Int) - (Nat.log2 40033065183423689990269516606404025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G026082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G026082E0LogDown_exact : rdn (q11EdgeS000G026082E0LogArgument / pow2z q11EdgeS000G026082E0LogK) = q11EdgeS000G026082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G026082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G026082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E0LogArgument = N3.frac (231705170555338257159302239905421139060161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320264521467389519922156132851232200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231705170555338257159302239905421139060161 : Int) * 1 * (320264521467389519922156132851232200000000 : Int) = (231705170555338257159302239905421139060161 : Int) * 40033065183423689990269516606404025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E0LogArgument / pow2z q11EdgeS000G026082E0LogK) = N3.frac (231705170555338257159302239905421139060161) (320264521467389519922156132851232200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320264521467389519922156132851232200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795475340428 : Int) * 320264521467389519922156132851232200000000 ≤ (231705170555338257159302239905421139060161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133480554954653699170532320562294302631936 rfl
  have hInt18 : (231705170555338257159302239905421139060161 : Int) * 1099511627776 < ((795475340428 : Int)+1) * 320264521467389519922156132851232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186783966512735820751623812288937897368063 rfl
  have hBridge19 : (rdn (q11EdgeS000G026082E0LogArgument / pow2z q11EdgeS000G026082E0LogK)) = N3.frac (795475340428) 1099511627776 := root129_rdn_cert (795475340428 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082E0LogDown = N3.frac (198868835107) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795475340428 : Int) * 274877906944 = (198868835107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G026082E0LogArgument / pow2z q11EdgeS000G026082E0LogK)) = q11EdgeS000G026082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082E0LogUp_exact : rup (q11EdgeS000G026082E0LogArgument / pow2z q11EdgeS000G026082E0LogK) = q11EdgeS000G026082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G026082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G026082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G026082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E0LogArgument = N3.frac (231705170555338257159302239905421139060161) (40033065183423689990269516606404025000000) := rfl
  have hInt10 : (40033065183423689990269516606404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320264521467389519922156132851232200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231705170555338257159302239905421139060161 : Int) * 1 * (320264521467389519922156132851232200000000 : Int) = (231705170555338257159302239905421139060161 : Int) * 40033065183423689990269516606404025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E0LogArgument / pow2z q11EdgeS000G026082E0LogK) = N3.frac (231705170555338257159302239905421139060161) (320264521467389519922156132851232200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320264521467389519922156132851232200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795475340429 : Int)-1) * 320264521467389519922156132851232200000000 < (231705170555338257159302239905421139060161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133480554954653699170532320562294302631935 rfl
  have hInt18 : (231705170555338257159302239905421139060161 : Int) * 1099511627776 ≤ (795475340429 : Int) * 320264521467389519922156132851232200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186783966512735820751623812288937897368064 rfl
  have hBridge19 : (rup (q11EdgeS000G026082E0LogArgument / pow2z q11EdgeS000G026082E0LogK)) = N3.frac (795475340429) 1099511627776 := root129_rup_cert (795475340429 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G026082E0LogUp = N3.frac (795475340429) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795475340429 : Int) * 1099511627776 = (795475340429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G026082E0LogArgument / pow2z q11EdgeS000G026082E0LogK)) = q11EdgeS000G026082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G026082E0LogY_exact : logCoordinate q11EdgeS000G026082E0LogDown = q11EdgeS000G026082E0LogY := by
  have hBridge1 : q11EdgeS000G026082E0LogDown = N3.frac (198868835107) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((198868835107 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-76009071837 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G026082E0LogDown - (1 : Rat)) = N3.frac (-76009071837) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((198868835107 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (473746742051 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G026082E0LogDown + (1 : Rat)) = N3.frac (473746742051) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-76009071837 : Int) * 274877906944 * (473746742051 : Int) = (-76009071837 : Int) * 274877906944 * (473746742051 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G026082E0LogDown - (1 : Rat)) / (q11EdgeS000G026082E0LogDown + (1 : Rat))) = N3.frac (-76009071837) (473746742051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G026082E0LogDown = ((q11EdgeS000G026082E0LogDown - (1 : Rat)) / (q11EdgeS000G026082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G026082E0LogDown = N3.frac (-76009071837) (473746742051) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt23 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-76009071837 : Int) * 473746742051 = (-76009071837 : Int) * 473746742051 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G026082E0LogDown = q11EdgeS000G026082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G026082E0LogH0 : Rat := ((221152489236510267272167472843126419032295225515256876856394168180495533687767515162560593817813013764382107839003295212 : Rat) / 219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385)
def q11EdgeS000G026082E0LogH1 : Rat := ((992226851798866407665450419672769288473259311947475682356634269508989977534249261563702844272449 : Rat) / 2930568485561744598178496063394877983788616794383309128277702174002295436221281893058521462893155)
def q11EdgeS000G026082E0LogH2 : Rat := ((886831781960970245166047829317429614526209338503446745197806540870937952 : Rat) / 4352493664285701379933204754572065063408144210332053933541425750649823385)
def q11EdgeS000G026082E0LogH3 : Rat := ((565413800947679896672699943080924828971279307495 : Rat) / 3878606050187398052101883582912748603264385856477)
def q11EdgeS000G026082E0LogH4 : Rat := ((2520792142657004087543732 : Rat) / 22219161584789736436973499)
def q11EdgeS000G026082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082E0LogP1 : Rat := ((5777379001522226554569 : Rat) / 224435975603936731686601)
def q11EdgeS000G026082E0LogP2 : Rat := ((33378108127229959461535762985435008734775761 : Rat) / 50371507145290883793530955622243488354082933201)
def q11EdgeS000G026082E0LogP3 : Rat := ((192837981004796738496472823102116652299803385986429126599845002009 : Rat) / 11305178348794029558268064297589779385475699247615724502705001949739801)
def q11EdgeS000G026082E0LogP4 : Rat := ((1114098102153054671672987670164537913417065444408340179292527944637344378377594953129121 : Rat) / 2537288732088090561193503085190370548734733155310224353487188029439216827897213760223828106401)
def q11EdgeS000G026082E0LogP5 : Rat := ((6436566981014822561467720046426989429900555285417243945669382282113508560538227066021815381465384905209503849 : Rat) / 569458871975066255192282226889783653830872165753201167350830401486315472216027532500679674901363615844180716814033001)
def q11EdgeS000G026082E0LogP6 : Rat := ((37186486918006347734112598356968208471513849033197495230008023800650738793669962239946241869681273695793039424226254703177214036081 : Rat) / 127807057498041300644238732693370982305086686077786222533330913890780779677699961899408914322624029932085602316581857749745124895291603519601)
theorem q11EdgeS000G026082E0LogH6_exact : hsum (q11EdgeS000G026082E0LogY ^ 2) 6 0 = q11EdgeS000G026082E0LogH6 := by
  have hBridge1 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt2 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge6 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge8 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G026082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G026082E0LogH5_exact : hsum (q11EdgeS000G026082E0LogY ^ 2) 5 1 = q11EdgeS000G026082E0LogH5 := by
  have hBridge1 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt2 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge6 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge8 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5777379001522226554569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 224435975603936731686601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH6)) = q11EdgeS000G026082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082E0LogY ^ 2) 5 0 q11EdgeS000G026082E0LogH6 q11EdgeS000G026082E0LogH5 q11EdgeS000G026082E0LogH6_exact hBridge32
theorem q11EdgeS000G026082E0LogH4_exact : hsum (q11EdgeS000G026082E0LogY ^ 2) 4 2 = q11EdgeS000G026082E0LogH4 := by
  have hBridge1 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt2 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge6 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge8 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E0LogH4 = N3.frac (2520792142657004087543732) (22219161584789736436973499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2468795731643304048552611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5777379001522226554569 : Int) * (1 : Int) * (2468795731643304048552611 : Int) = (5777379001522226554569 : Int) * 224435975603936731686601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH5) = N3.frac (5777379001522226554569) (2468795731643304048552611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2468795731643304048552611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22219161584789736436973499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2468795731643304048552611 + (5777379001522226554569 : Int) * 9) * (22219161584789736436973499 : Int) = (2520792142657004087543732 : Int) * 9 * 2468795731643304048552611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH5)) = N3.frac (2520792142657004087543732) (22219161584789736436973499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22219161584789736436973499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22219161584789736436973499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2520792142657004087543732 : Int) * 22219161584789736436973499 = (2520792142657004087543732 : Int) * 22219161584789736436973499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH5)) = q11EdgeS000G026082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082E0LogY ^ 2) 4 1 q11EdgeS000G026082E0LogH5 q11EdgeS000G026082E0LogH4 q11EdgeS000G026082E0LogH5_exact hBridge32
theorem q11EdgeS000G026082E0LogH3_exact : hsum (q11EdgeS000G026082E0LogY ^ 2) 3 3 = q11EdgeS000G026082E0LogH3 := by
  have hBridge1 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt2 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge6 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge8 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E0LogH3 = N3.frac (565413800947679896672699943080924828971279307495) (3878606050187398052101883582912748603264385856477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082E0LogH4 = N3.frac (2520792142657004087543732) (22219161584789736436973499) := rfl
  have hInt19 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22219161584789736436973499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (554086578598199721728840511844678371894912265211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5777379001522226554569 : Int) * (2520792142657004087543732 : Int) * (554086578598199721728840511844678371894912265211 : Int) = (1618174621354310706265633033749493868052434612 : Int) * 224435975603936731686601 * 22219161584789736436973499 := rfl
  have hBridge23 : ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH4) = N3.frac (1618174621354310706265633033749493868052434612) (554086578598199721728840511844678371894912265211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (554086578598199721728840511844678371894912265211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3878606050187398052101883582912748603264385856477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 554086578598199721728840511844678371894912265211 + (1618174621354310706265633033749493868052434612 : Int) * 7) * (3878606050187398052101883582912748603264385856477 : Int) = (565413800947679896672699943080924828971279307495 : Int) * 7 * 554086578598199721728840511844678371894912265211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH4)) = N3.frac (565413800947679896672699943080924828971279307495) (3878606050187398052101883582912748603264385856477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3878606050187398052101883582912748603264385856477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3878606050187398052101883582912748603264385856477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (565413800947679896672699943080924828971279307495 : Int) * 3878606050187398052101883582912748603264385856477 = (565413800947679896672699943080924828971279307495 : Int) * 3878606050187398052101883582912748603264385856477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH4)) = q11EdgeS000G026082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082E0LogY ^ 2) 3 2 q11EdgeS000G026082E0LogH4 q11EdgeS000G026082E0LogH3 q11EdgeS000G026082E0LogH4_exact hBridge32
theorem q11EdgeS000G026082E0LogH2_exact : hsum (q11EdgeS000G026082E0LogY ^ 2) 2 4 = q11EdgeS000G026082E0LogH2 := by
  have hBridge1 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt2 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge6 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge8 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E0LogH2 = N3.frac (886831781960970245166047829317429614526209338503446745197806540870937952) (4352493664285701379933204754572065063408144210332053933541425750649823385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082E0LogH3 = N3.frac (565413800947679896672699943080924828971279307495) (3878606050187398052101883582912748603264385856477) := rfl
  have hInt19 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3878606050187398052101883582912748603264385856477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (870498732857140275986640950914413012681628842066410786708285150129964677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5777379001522226554569 : Int) * (565413800947679896672699943080924828971279307495 : Int) * (870498732857140275986640950914413012681628842066410786708285150129964677 : Int) = (3266609820765993835881375680603320368916099287407191697904278148194655 : Int) * 224435975603936731686601 * 3878606050187398052101883582912748603264385856477 := rfl
  have hBridge23 : ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH3) = N3.frac (3266609820765993835881375680603320368916099287407191697904278148194655) (870498732857140275986640950914413012681628842066410786708285150129964677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (870498732857140275986640950914413012681628842066410786708285150129964677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4352493664285701379933204754572065063408144210332053933541425750649823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 870498732857140275986640950914413012681628842066410786708285150129964677 + (3266609820765993835881375680603320368916099287407191697904278148194655 : Int) * 5) * (4352493664285701379933204754572065063408144210332053933541425750649823385 : Int) = (886831781960970245166047829317429614526209338503446745197806540870937952 : Int) * 5 * 870498732857140275986640950914413012681628842066410786708285150129964677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH3)) = N3.frac (886831781960970245166047829317429614526209338503446745197806540870937952) (4352493664285701379933204754572065063408144210332053933541425750649823385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4352493664285701379933204754572065063408144210332053933541425750649823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4352493664285701379933204754572065063408144210332053933541425750649823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (886831781960970245166047829317429614526209338503446745197806540870937952 : Int) * 4352493664285701379933204754572065063408144210332053933541425750649823385 = (886831781960970245166047829317429614526209338503446745197806540870937952 : Int) * 4352493664285701379933204754572065063408144210332053933541425750649823385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH3)) = q11EdgeS000G026082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082E0LogY ^ 2) 2 3 q11EdgeS000G026082E0LogH3 q11EdgeS000G026082E0LogH2 q11EdgeS000G026082E0LogH3_exact hBridge32
theorem q11EdgeS000G026082E0LogH1_exact : hsum (q11EdgeS000G026082E0LogY ^ 2) 1 5 = q11EdgeS000G026082E0LogH1 := by
  have hBridge1 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt2 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge6 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge8 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E0LogH1 = N3.frac (992226851798866407665450419672769288473259311947475682356634269508989977534249261563702844272449) (2930568485561744598178496063394877983788616794383309128277702174002295436221281893058521462893155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082E0LogH2 = N3.frac (886831781960970245166047829317429614526209338503446745197806540870937952) (4352493664285701379933204754572065063408144210332053933541425750649823385) := rfl
  have hInt19 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4352493664285701379933204754572065063408144210332053933541425750649823385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (976856161853914866059498687798292661262872264794436376092567391334098478740427297686173820964385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5777379001522226554569 : Int) * (886831781960970245166047829317429614526209338503446745197806540870937952 : Int) * (976856161853914866059498687798292661262872264794436376092567391334098478740427297686173820964385 : Int) = (5123563314983847201983910624825542403462349051013102088022292724963832931273987959176341102688 : Int) * 224435975603936731686601 * 4352493664285701379933204754572065063408144210332053933541425750649823385 := rfl
  have hBridge23 : ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH2) = N3.frac (5123563314983847201983910624825542403462349051013102088022292724963832931273987959176341102688) (976856161853914866059498687798292661262872264794436376092567391334098478740427297686173820964385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (976856161853914866059498687798292661262872264794436376092567391334098478740427297686173820964385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2930568485561744598178496063394877983788616794383309128277702174002295436221281893058521462893155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 976856161853914866059498687798292661262872264794436376092567391334098478740427297686173820964385 + (5123563314983847201983910624825542403462349051013102088022292724963832931273987959176341102688 : Int) * 3) * (2930568485561744598178496063394877983788616794383309128277702174002295436221281893058521462893155 : Int) = (992226851798866407665450419672769288473259311947475682356634269508989977534249261563702844272449 : Int) * 3 * 976856161853914866059498687798292661262872264794436376092567391334098478740427297686173820964385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH2)) = N3.frac (992226851798866407665450419672769288473259311947475682356634269508989977534249261563702844272449) (2930568485561744598178496063394877983788616794383309128277702174002295436221281893058521462893155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2930568485561744598178496063394877983788616794383309128277702174002295436221281893058521462893155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2930568485561744598178496063394877983788616794383309128277702174002295436221281893058521462893155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (992226851798866407665450419672769288473259311947475682356634269508989977534249261563702844272449 : Int) * 2930568485561744598178496063394877983788616794383309128277702174002295436221281893058521462893155 = (992226851798866407665450419672769288473259311947475682356634269508989977534249261563702844272449 : Int) * 2930568485561744598178496063394877983788616794383309128277702174002295436221281893058521462893155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH2)) = q11EdgeS000G026082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082E0LogY ^ 2) 1 4 q11EdgeS000G026082E0LogH2 q11EdgeS000G026082E0LogH1 q11EdgeS000G026082E0LogH2_exact hBridge32
theorem q11EdgeS000G026082E0LogH0_exact : hsum (q11EdgeS000G026082E0LogY ^ 2) 0 6 = q11EdgeS000G026082E0LogH0 := by
  have hBridge1 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt2 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge6 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge8 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G026082E0LogH0 = N3.frac (221152489236510267272167472843126419032295225515256876856394168180495533687767515162560593817813013764382107839003295212) (219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G026082E0LogH1 = N3.frac (992226851798866407665450419672769288473259311947475682356634269508989977534249261563702844272449) (2930568485561744598178496063394877983788616794383309128277702174002295436221281893058521462893155) := rfl
  have hInt19 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2930568485561744598178496063394877983788616794383309128277702174002295436221281893058521462893155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5777379001522226554569 : Int) * (992226851798866407665450419672769288473259311947475682356634269508989977534249261563702844272449 : Int) * (219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 : Int) = (1910823526109759023138815490559712307409441700274427426324463608264076884596915149798918980788021664372531865600589827 : Int) * 224435975603936731686601 * 2930568485561744598178496063394877983788616794383309128277702174002295436221281893058521462893155 := rfl
  have hBridge23 : ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH1) = N3.frac (1910823526109759023138815490559712307409441700274427426324463608264076884596915149798918980788021664372531865600589827) (219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 + (1910823526109759023138815490559712307409441700274427426324463608264076884596915149798918980788021664372531865600589827 : Int) * 1) * (219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 : Int) = (221152489236510267272167472843126419032295225515256876856394168180495533687767515162560593817813013764382107839003295212 : Int) * 1 * 219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH1)) = N3.frac (221152489236510267272167472843126419032295225515256876856394168180495533687767515162560593817813013764382107839003295212) (219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (221152489236510267272167472843126419032295225515256876856394168180495533687767515162560593817813013764382107839003295212 : Int) * 219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 = (221152489236510267272167472843126419032295225515256876856394168180495533687767515162560593817813013764382107839003295212 : Int) * 219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G026082E0LogY ^ 2) * q11EdgeS000G026082E0LogH1)) = q11EdgeS000G026082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G026082E0LogY ^ 2) 0 5 q11EdgeS000G026082E0LogH1 q11EdgeS000G026082E0LogH0 q11EdgeS000G026082E0LogH1_exact hBridge32
theorem q11EdgeS000G026082E0LogP0_exact : (q11EdgeS000G026082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G026082E0LogP0 := by
  have hBridge1 : q11EdgeS000G026082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G026082E0LogP1_exact : (q11EdgeS000G026082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G026082E0LogP1 := by
  have hBridge1 : q11EdgeS000G026082E0LogP1 = N3.frac (5777379001522226554569) (224435975603936731686601) := rfl
  have hBridge2 : q11EdgeS000G026082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt4 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge8 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge10 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5777379001522226554569 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 1 * 224435975603936731686601 := rfl
  have hBridge15 : (q11EdgeS000G026082E0LogP0 * (q11EdgeS000G026082E0LogY ^ 2)) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5777379001522226554569 : Int) * 224435975603936731686601 = (5777379001522226554569 : Int) * 224435975603936731686601 := rfl
  have hBridge19 : (q11EdgeS000G026082E0LogP0 * (q11EdgeS000G026082E0LogY ^ 2)) = q11EdgeS000G026082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E0LogY ^ 2) 0 q11EdgeS000G026082E0LogP0 q11EdgeS000G026082E0LogP1 q11EdgeS000G026082E0LogP0_exact hBridge19
theorem q11EdgeS000G026082E0LogP2_exact : (q11EdgeS000G026082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G026082E0LogP2 := by
  have hBridge1 : q11EdgeS000G026082E0LogP2 = N3.frac (33378108127229959461535762985435008734775761) (50371507145290883793530955622243488354082933201) := rfl
  have hBridge2 : q11EdgeS000G026082E0LogP1 = N3.frac (5777379001522226554569) (224435975603936731686601) := rfl
  have hBridge3 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt4 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge8 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge10 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge9.trans hBridge8
  have hInt11 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50371507145290883793530955622243488354082933201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5777379001522226554569 : Int) * (5777379001522226554569 : Int) * (50371507145290883793530955622243488354082933201 : Int) = (33378108127229959461535762985435008734775761 : Int) * 224435975603936731686601 * 224435975603936731686601 := rfl
  have hBridge15 : (q11EdgeS000G026082E0LogP1 * (q11EdgeS000G026082E0LogY ^ 2)) = N3.frac (33378108127229959461535762985435008734775761) (50371507145290883793530955622243488354082933201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50371507145290883793530955622243488354082933201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50371507145290883793530955622243488354082933201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33378108127229959461535762985435008734775761 : Int) * 50371507145290883793530955622243488354082933201 = (33378108127229959461535762985435008734775761 : Int) * 50371507145290883793530955622243488354082933201 := rfl
  have hBridge19 : (q11EdgeS000G026082E0LogP1 * (q11EdgeS000G026082E0LogY ^ 2)) = q11EdgeS000G026082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E0LogY ^ 2) 1 q11EdgeS000G026082E0LogP1 q11EdgeS000G026082E0LogP2 q11EdgeS000G026082E0LogP1_exact hBridge19
theorem q11EdgeS000G026082E0LogP3_exact : (q11EdgeS000G026082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G026082E0LogP3 := by
  have hBridge1 : q11EdgeS000G026082E0LogP3 = N3.frac (192837981004796738496472823102116652299803385986429126599845002009) (11305178348794029558268064297589779385475699247615724502705001949739801) := rfl
  have hBridge2 : q11EdgeS000G026082E0LogP2 = N3.frac (33378108127229959461535762985435008734775761) (50371507145290883793530955622243488354082933201) := rfl
  have hBridge3 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt4 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge8 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge10 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge9.trans hBridge8
  have hInt11 : (50371507145290883793530955622243488354082933201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11305178348794029558268064297589779385475699247615724502705001949739801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33378108127229959461535762985435008734775761 : Int) * (5777379001522226554569 : Int) * (11305178348794029558268064297589779385475699247615724502705001949739801 : Int) = (192837981004796738496472823102116652299803385986429126599845002009 : Int) * 50371507145290883793530955622243488354082933201 * 224435975603936731686601 := rfl
  have hBridge15 : (q11EdgeS000G026082E0LogP2 * (q11EdgeS000G026082E0LogY ^ 2)) = N3.frac (192837981004796738496472823102116652299803385986429126599845002009) (11305178348794029558268064297589779385475699247615724502705001949739801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11305178348794029558268064297589779385475699247615724502705001949739801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11305178348794029558268064297589779385475699247615724502705001949739801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (192837981004796738496472823102116652299803385986429126599845002009 : Int) * 11305178348794029558268064297589779385475699247615724502705001949739801 = (192837981004796738496472823102116652299803385986429126599845002009 : Int) * 11305178348794029558268064297589779385475699247615724502705001949739801 := rfl
  have hBridge19 : (q11EdgeS000G026082E0LogP2 * (q11EdgeS000G026082E0LogY ^ 2)) = q11EdgeS000G026082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E0LogY ^ 2) 2 q11EdgeS000G026082E0LogP2 q11EdgeS000G026082E0LogP3 q11EdgeS000G026082E0LogP2_exact hBridge19
theorem q11EdgeS000G026082E0LogP4_exact : (q11EdgeS000G026082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G026082E0LogP4 := by
  have hBridge1 : q11EdgeS000G026082E0LogP4 = N3.frac (1114098102153054671672987670164537913417065444408340179292527944637344378377594953129121) (2537288732088090561193503085190370548734733155310224353487188029439216827897213760223828106401) := rfl
  have hBridge2 : q11EdgeS000G026082E0LogP3 = N3.frac (192837981004796738496472823102116652299803385986429126599845002009) (11305178348794029558268064297589779385475699247615724502705001949739801) := rfl
  have hBridge3 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt4 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge8 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge10 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge9.trans hBridge8
  have hInt11 : (11305178348794029558268064297589779385475699247615724502705001949739801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2537288732088090561193503085190370548734733155310224353487188029439216827897213760223828106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (192837981004796738496472823102116652299803385986429126599845002009 : Int) * (5777379001522226554569 : Int) * (2537288732088090561193503085190370548734733155310224353487188029439216827897213760223828106401 : Int) = (1114098102153054671672987670164537913417065444408340179292527944637344378377594953129121 : Int) * 11305178348794029558268064297589779385475699247615724502705001949739801 * 224435975603936731686601 := rfl
  have hBridge15 : (q11EdgeS000G026082E0LogP3 * (q11EdgeS000G026082E0LogY ^ 2)) = N3.frac (1114098102153054671672987670164537913417065444408340179292527944637344378377594953129121) (2537288732088090561193503085190370548734733155310224353487188029439216827897213760223828106401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2537288732088090561193503085190370548734733155310224353487188029439216827897213760223828106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2537288732088090561193503085190370548734733155310224353487188029439216827897213760223828106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1114098102153054671672987670164537913417065444408340179292527944637344378377594953129121 : Int) * 2537288732088090561193503085190370548734733155310224353487188029439216827897213760223828106401 = (1114098102153054671672987670164537913417065444408340179292527944637344378377594953129121 : Int) * 2537288732088090561193503085190370548734733155310224353487188029439216827897213760223828106401 := rfl
  have hBridge19 : (q11EdgeS000G026082E0LogP3 * (q11EdgeS000G026082E0LogY ^ 2)) = q11EdgeS000G026082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E0LogY ^ 2) 3 q11EdgeS000G026082E0LogP3 q11EdgeS000G026082E0LogP4 q11EdgeS000G026082E0LogP3_exact hBridge19
theorem q11EdgeS000G026082E0LogP5_exact : (q11EdgeS000G026082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G026082E0LogP5 := by
  have hBridge1 : q11EdgeS000G026082E0LogP5 = N3.frac (6436566981014822561467720046426989429900555285417243945669382282113508560538227066021815381465384905209503849) (569458871975066255192282226889783653830872165753201167350830401486315472216027532500679674901363615844180716814033001) := rfl
  have hBridge2 : q11EdgeS000G026082E0LogP4 = N3.frac (1114098102153054671672987670164537913417065444408340179292527944637344378377594953129121) (2537288732088090561193503085190370548734733155310224353487188029439216827897213760223828106401) := rfl
  have hBridge3 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt4 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge8 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge10 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge9.trans hBridge8
  have hInt11 : (2537288732088090561193503085190370548734733155310224353487188029439216827897213760223828106401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (569458871975066255192282226889783653830872165753201167350830401486315472216027532500679674901363615844180716814033001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1114098102153054671672987670164537913417065444408340179292527944637344378377594953129121 : Int) * (5777379001522226554569 : Int) * (569458871975066255192282226889783653830872165753201167350830401486315472216027532500679674901363615844180716814033001 : Int) = (6436566981014822561467720046426989429900555285417243945669382282113508560538227066021815381465384905209503849 : Int) * 2537288732088090561193503085190370548734733155310224353487188029439216827897213760223828106401 * 224435975603936731686601 := rfl
  have hBridge15 : (q11EdgeS000G026082E0LogP4 * (q11EdgeS000G026082E0LogY ^ 2)) = N3.frac (6436566981014822561467720046426989429900555285417243945669382282113508560538227066021815381465384905209503849) (569458871975066255192282226889783653830872165753201167350830401486315472216027532500679674901363615844180716814033001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (569458871975066255192282226889783653830872165753201167350830401486315472216027532500679674901363615844180716814033001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (569458871975066255192282226889783653830872165753201167350830401486315472216027532500679674901363615844180716814033001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6436566981014822561467720046426989429900555285417243945669382282113508560538227066021815381465384905209503849 : Int) * 569458871975066255192282226889783653830872165753201167350830401486315472216027532500679674901363615844180716814033001 = (6436566981014822561467720046426989429900555285417243945669382282113508560538227066021815381465384905209503849 : Int) * 569458871975066255192282226889783653830872165753201167350830401486315472216027532500679674901363615844180716814033001 := rfl
  have hBridge19 : (q11EdgeS000G026082E0LogP4 * (q11EdgeS000G026082E0LogY ^ 2)) = q11EdgeS000G026082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E0LogY ^ 2) 4 q11EdgeS000G026082E0LogP4 q11EdgeS000G026082E0LogP5 q11EdgeS000G026082E0LogP4_exact hBridge19
theorem q11EdgeS000G026082E0LogP6_exact : (q11EdgeS000G026082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G026082E0LogP6 := by
  have hBridge1 : q11EdgeS000G026082E0LogP6 = N3.frac (37186486918006347734112598356968208471513849033197495230008023800650738793669962239946241869681273695793039424226254703177214036081) (127807057498041300644238732693370982305086686077786222533330913890780779677699961899408914322624029932085602316581857749745124895291603519601) := rfl
  have hBridge2 : q11EdgeS000G026082E0LogP5 = N3.frac (6436566981014822561467720046426989429900555285417243945669382282113508560538227066021815381465384905209503849) (569458871975066255192282226889783653830872165753201167350830401486315472216027532500679674901363615844180716814033001) := rfl
  have hBridge3 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hInt4 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge8 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge10 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge9.trans hBridge8
  have hInt11 : (569458871975066255192282226889783653830872165753201167350830401486315472216027532500679674901363615844180716814033001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127807057498041300644238732693370982305086686077786222533330913890780779677699961899408914322624029932085602316581857749745124895291603519601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6436566981014822561467720046426989429900555285417243945669382282113508560538227066021815381465384905209503849 : Int) * (5777379001522226554569 : Int) * (127807057498041300644238732693370982305086686077786222533330913890780779677699961899408914322624029932085602316581857749745124895291603519601 : Int) = (37186486918006347734112598356968208471513849033197495230008023800650738793669962239946241869681273695793039424226254703177214036081 : Int) * 569458871975066255192282226889783653830872165753201167350830401486315472216027532500679674901363615844180716814033001 * 224435975603936731686601 := rfl
  have hBridge15 : (q11EdgeS000G026082E0LogP5 * (q11EdgeS000G026082E0LogY ^ 2)) = N3.frac (37186486918006347734112598356968208471513849033197495230008023800650738793669962239946241869681273695793039424226254703177214036081) (127807057498041300644238732693370982305086686077786222533330913890780779677699961899408914322624029932085602316581857749745124895291603519601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127807057498041300644238732693370982305086686077786222533330913890780779677699961899408914322624029932085602316581857749745124895291603519601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127807057498041300644238732693370982305086686077786222533330913890780779677699961899408914322624029932085602316581857749745124895291603519601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37186486918006347734112598356968208471513849033197495230008023800650738793669962239946241869681273695793039424226254703177214036081 : Int) * 127807057498041300644238732693370982305086686077786222533330913890780779677699961899408914322624029932085602316581857749745124895291603519601 = (37186486918006347734112598356968208471513849033197495230008023800650738793669962239946241869681273695793039424226254703177214036081 : Int) * 127807057498041300644238732693370982305086686077786222533330913890780779677699961899408914322624029932085602316581857749745124895291603519601 := rfl
  have hBridge19 : (q11EdgeS000G026082E0LogP5 * (q11EdgeS000G026082E0LogY ^ 2)) = q11EdgeS000G026082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E0LogY ^ 2) 5 q11EdgeS000G026082E0LogP5 q11EdgeS000G026082E0LogP6 q11EdgeS000G026082E0LogP5_exact hBridge19
def q11EdgeS000G026082E0LogPositive : QI := ⟨((965239270323 : Rat) / 549755813888), ((1930478540859 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082E0LogPositive_exact : logPos q11EdgeS000G026082E0LogArgument q11EdgeS000G026082E0LogK = q11EdgeS000G026082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G026082E0LogArgument q11EdgeS000G026082E0LogK q11EdgeS000G026082E0LogDown q11EdgeS000G026082E0LogUp q11EdgeS000G026082E0LogY q11EdgeS000G026082E0LogH0 q11EdgeS000G026082E0LogP6 q11EdgeS000G026082E0LogPositive
    q11EdgeS000G026082E0LogDown_exact q11EdgeS000G026082E0LogUp_exact q11EdgeS000G026082E0LogY_exact q11EdgeS000G026082E0LogH0_exact q11EdgeS000G026082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E0LogDown = N3.frac (198868835107) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G026082E0LogUp = N3.frac (795475340429) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G026082E0LogY = N3.frac (-76009071837) (473746742051) := rfl
  have hBridge7 : q11EdgeS000G026082E0LogH0 = N3.frac (221152489236510267272167472843126419032295225515256876856394168180495533687767515162560593817813013764382107839003295212) (219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385) := rfl
  have hBridge8 : q11EdgeS000G026082E0LogP6 = N3.frac (37186486918006347734112598356968208471513849033197495230008023800650738793669962239946241869681273695793039424226254703177214036081) (127807057498041300644238732693370982305086686077786222533330913890780779677699961899408914322624029932085602316581857749745124895291603519601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (198868835107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198868835106 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G026082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (473746742051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473746742050 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-76009071837 : Int) * 1 < (0 : Int) * 473746742051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76009071836 rfl
  have hBridge16 : q11EdgeS000G026082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G026082E0LogY) = N3.frac (76009071837) (473746742051) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-76009071837) (473746742051))
  have hInt18 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-76009071837 : Int) * (221152489236510267272167472843126419032295225515256876856394168180495533687767515162560593817813013764382107839003295212 : Int) * (103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635 : Int) = (-16809595441309278188278247474027942615898291819181275292485927062019144602331174588146054908363527453450389426652282296248626144444 : Int) * 473746742051 * 219241665710400508249028657352566706724885783814982449430069704572231456803170600012761674837024992100009575973402705385 := rfl
  have hBridge22 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogH0) = N3.frac (-16809595441309278188278247474027942615898291819181275292485927062019144602331174588146054908363527453450389426652282296248626144444) (103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16809595441309278188278247474027942615898291819181275292485927062019144602331174588146054908363527453450389426652282296248626144444 : Int) * (103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635 : Int) = (-33619190882618556376556494948055885231796583638362550584971854124038289204662349176292109816727054906900778853304564592497252288888 : Int) * 1 * 103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogH0)) = N3.frac (-33619190882618556376556494948055885231796583638362550584971854124038289204662349176292109816727054906900778853304564592497252288888) (103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (127807057498041300644238732693370982305086686077786222533330913890780779677699961899408914322624029932085602316581857749745124895291603519601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60548177100821897494050707016549563231736387654487402487619604212839814816959986766931802942970125701689860889124673403394878994764489677026578669441651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76009071837 : Int) * (37186486918006347734112598356968208471513849033197495230008023800650738793669962239946241869681273695793039424226254703177214036081 : Int) * (60548177100821897494050707016549563231736387654487402487619604212839814816959986766931802942970125701689860889124673403394878994764489677026578669441651 : Int) = (2826510355516405213744166663961524727236488119304681412746144719150067772315182880765151329290781124637191618280586511875255973810005438950797 : Int) * 473746742051 * 127807057498041300644238732693370982305086686077786222533330913890780779677699961899408914322624029932085602316581857749745124895291603519601 := rfl
  have hBridge32 : ((-q11EdgeS000G026082E0LogY) * q11EdgeS000G026082E0LogP6) = N3.frac (2826510355516405213744166663961524727236488119304681412746144719150067772315182880765151329290781124637191618280586511875255973810005438950797) (60548177100821897494050707016549563231736387654487402487619604212839814816959986766931802942970125701689860889124673403394878994764489677026578669441651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (473746742051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-76009071837 : Int) * (-76009071837 : Int) * (224435975603936731686601 : Int) = (5777379001522226554569 : Int) * 473746742051 * 473746742051 := rfl
  have hBridge37 : (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) = N3.frac (5777379001522226554569) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G026082E0LogY ^ 2) = (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogY) := pow_two q11EdgeS000G026082E0LogY
  have hBridge39 : (q11EdgeS000G026082E0LogY ^ 2) = N3.frac (5777379001522226554569) (224435975603936731686601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 224435975603936731686601 - (5777379001522226554569 : Int) * 1) * (224435975603936731686601 : Int) = (218658596602414505132032 : Int) * 1 * 224435975603936731686601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G026082E0LogY ^ 2)) = N3.frac (218658596602414505132032) (224435975603936731686601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (60548177100821897494050707016549563231736387654487402487619604212839814816959986766931802942970125701689860889124673403394878994764489677026578669441651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (224435975603936731686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (58989559922709381477685535907973550624711151672373772194376003819147120297384077247954791179505207772828906602657100605578656644187870066039732811333632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (218658596602414505132032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2826510355516405213744166663961524727236488119304681412746144719150067772315182880765151329290781124637191618280586511875255973810005438950797 : Int) * 224435975603936731686601 * (58989559922709381477685535907973550624711151672373772194376003819147120297384077247954791179505207772828906602657100605578656644187870066039732811333632 : Int) = (2826510355516405213744166663961524727236488119304681412746144719150067772315182880765151329290781124637191618280586511875255973810005438950797 : Int) * 60548177100821897494050707016549563231736387654487402487619604212839814816959986766931802942970125701689860889124673403394878994764489677026578669441651 * (218658596602414505132032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G026082E0LogY) * q11EdgeS000G026082E0LogP6) / ((1 : Rat) - (q11EdgeS000G026082E0LogY ^ 2))) = N3.frac (2826510355516405213744166663961524727236488119304681412746144719150067772315182880765151329290781124637191618280586511875255973810005438950797) (58989559922709381477685535907973550624711151672373772194376003819147120297384077247954791179505207772828906602657100605578656644187870066039732811333632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (58989559922709381477685535907973550624711151672373772194376003819147120297384077247954791179505207772828906602657100605578656644187870066039732811333632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (29494779961354690738842767953986775312355575836186886097188001909573560148692038623977395589752603886414453301328550302789328322093935033019866405666816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2826510355516405213744166663961524727236488119304681412746144719150067772315182880765151329290781124637191618280586511875255973810005438950797 : Int) * (29494779961354690738842767953986775312355575836186886097188001909573560148692038623977395589752603886414453301328550302789328322093935033019866405666816 : Int) = (2826510355516405213744166663961524727236488119304681412746144719150067772315182880765151329290781124637191618280586511875255973810005438950797 : Int) * 1 * 58989559922709381477685535907973550624711151672373772194376003819147120297384077247954791179505207772828906602657100605578656644187870066039732811333632 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G026082E0LogY) * q11EdgeS000G026082E0LogP6) / ((1 : Rat) - (q11EdgeS000G026082E0LogY ^ 2)))) = N3.frac (2826510355516405213744166663961524727236488119304681412746144719150067772315182880765151329290781124637191618280586511875255973810005438950797) (29494779961354690738842767953986775312355575836186886097188001909573560148692038623977395589752603886414453301328550302789328322093935033019866405666816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G026082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G026082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G026082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G026082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795475340429 : Int) * 274877906944 - (198868835107 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G026082E0LogUp - q11EdgeS000G026082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795475340428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (198868835107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (795475340428 : Int) = (1 : Int) * 1099511627776 * (198868835107 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G026082E0LogUp - q11EdgeS000G026082E0LogDown) / q11EdgeS000G026082E0LogDown) = N3.frac (1) (795475340428) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (29494779961354690738842767953986775312355575836186886097188001909573560148692038623977395589752603886414453301328550302789328322093935033019866405666816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-33619190882618556376556494948055885231796583638362550584971854124038289204662349176292109816727054906900778853304564592497252288888 : Int) * 29494779961354690738842767953986775312355575836186886097188001909573560148692038623977395589752603886414453301328550302789328322093935033019866405666816 - (2826510355516405213744166663961524727236488119304681412746144719150067772315182880765151329290781124637191618280586511875255973810005438950797 : Int) * 103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635) * (11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160 : Int) = (-3675562549739237776542151134308884434874871765582143366936685231108558910689358272805508104017835010902602913255631945379336730139625402414441461319287053 : Int) * 103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635 * 29494779961354690738842767953986775312355575836186886097188001909573560148692038623977395589752603886414453301328550302789328322093935033019866405666816 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082E0LogY) * q11EdgeS000G026082E0LogP6) / ((1 : Rat) - (q11EdgeS000G026082E0LogY ^ 2))))) = N3.frac (-3675562549739237776542151134308884434874871765582143366936685231108558910689358272805508104017835010902602913255631945379336730139625402414441461319287053) (11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G026082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1082943943512111276097723547199717378163995427792735209218729089277822557186740386031274538236117601038891269780301272065533771896950243731751305216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3675562549739237776542151134308884434874871765582143366936685231108558910689358272805508104017835010902602913255631945379336730139625402414441461319287053 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160) * (1082943943512111276097723547199717378163995427792735209218729089277822557186740386031274538236117601038891269780301272065533771896950243731751305216000000000000000000000 : Int) = (1901389663246567740139805180537576736865786260725537404618642803872588776741117312812493967424407073471843879570284880754416100304051017270926987922798382525561066729091 : Int) * 11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082E0LogY) * q11EdgeS000G026082E0LogP6) / ((1 : Rat) - (q11EdgeS000G026082E0LogY ^ 2))))) + ((q11EdgeS000G026082E0LogK : Rat) * L2.lo)) = N3.frac (1901389663246567740139805180537576736865786260725537404618642803872588776741117312812493967424407073471843879570284880754416100304051017270926987922798382525561066729091) (1082943943512111276097723547199717378163995427792735209218729089277822557186740386031274538236117601038891269780301272065533771896950243731751305216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29494779961354690738842767953986775312355575836186886097188001909573560148692038623977395589752603886414453301328550302789328322093935033019866405666816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-33619190882618556376556494948055885231796583638362550584971854124038289204662349176292109816727054906900778853304564592497252288888 : Int) * 29494779961354690738842767953986775312355575836186886097188001909573560148692038623977395589752603886414453301328550302789328322093935033019866405666816 + (2826510355516405213744166663961524727236488119304681412746144719150067772315182880765151329290781124637191618280586511875255973810005438950797 : Int) * 103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635) * (11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160 : Int) = (-3675562547562824802794519119725876103624497725610047515072080543294027476943806088122817285828668487348701447284994399303285115995678302580737273327173363 : Int) * 103865024852136681249351877006113284173565032447433441179239384294930711263599611323192702477154816396643549383301498704773143644635 * 29494779961354690738842767953986775312355575836186886097188001909573560148692038623977395589752603886414453301328550302789328322093935033019866405666816 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082E0LogY) * q11EdgeS000G026082E0LogP6) / ((1 : Rat) - (q11EdgeS000G026082E0LogY ^ 2))))) = N3.frac (-3675562547562824802794519119725876103624497725610047515072080543294027476943806088122817285828668487348701447284994399303285115995678302580737273327173363) (11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795475340428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3675562547562824802794519119725876103624497725610047515072080543294027476943806088122817285828668487348701447284994399303285115995678302580737273327173363 : Int) * 795475340428 + (1 : Int) * 11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160) * (11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160 : Int) = (-3675562547548549702476498182711861936170498655286955796605171568285977146393345178571995552520782921158453827331315403822624607021445118227047111059750643 : Int) * 11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160 * 795475340428 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082E0LogY) * q11EdgeS000G026082E0LogP6) / ((1 : Rat) - (q11EdgeS000G026082E0LogY ^ 2))))) + ((q11EdgeS000G026082E0LogUp - q11EdgeS000G026082E0LogDown) / q11EdgeS000G026082E0LogDown)) = N3.frac (-3675562547548549702476498182711861936170498655286955796605171568285977146393345178571995552520782921158453827331315403822624607021445118227047111059750643) (11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G026082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1082943943512111276097723547199717378163995427792735209218729089277822557186740386031274538236117601038891269780301272065533771896950243731751305216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3675562547548549702476498182711861936170498655286955796605171568285977146393345178571995552520782921158453827331315403822624607021445118227047111059750643 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160) * (1082943943512111276097723547199717378163995427792735209218729089277822557186740386031274538236117601038891269780301272065533771896950243731751305216000000000000000000000 : Int) = (1901389663455488035292442607147797375761558861593957270781637603764382754262848235171871829731840334804817643782939070726866434536497188057509555564204909564434543300989 : Int) * 11355490285121555934454465662284908495256896696931951147417380735185820657246434870231297302054752496269564521011491866573891404006164987712648566181724160 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082E0LogY) * q11EdgeS000G026082E0LogP6) / ((1 : Rat) - (q11EdgeS000G026082E0LogY ^ 2))))) + ((q11EdgeS000G026082E0LogUp - q11EdgeS000G026082E0LogDown) / q11EdgeS000G026082E0LogDown)) + ((q11EdgeS000G026082E0LogK : Rat) * L2.hi)) = N3.frac (1901389663455488035292442607147797375761558861593957270781637603764382754262848235171871829731840334804817643782939070726866434536497188057509555564204909564434543300989) (1082943943512111276097723547199717378163995427792735209218729089277822557186740386031274538236117601038891269780301272065533771896950243731751305216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1082943943512111276097723547199717378163995427792735209218729089277822557186740386031274538236117601038891269780301272065533771896950243731751305216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930478540646 : Int) * 1082943943512111276097723547199717378163995427792735209218729089277822557186740386031274538236117601038891269780301272065533771896950243731751305216000000000000000000000 ≤ (1901389663246567740139805180537576736865786260725537404618642803872588776741117312812493967424407073471843879570284880754416100304051017270926987922798382525561066729091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9340698672832783527648584135879666496034871344671721979266171296085432114668503552306162282219755120959903041059299076868909160352904255334782203562406993801422831616 rfl
  have hInt115 : (1901389663246567740139805180537576736865786260725537404618642803872588776741117312812493967424407073471843879570284880754416100304051017270926987922798382525561066729091 : Int) * 1099511627776 < ((1930478540646 : Int)+1) * 1082943943512111276097723547199717378163995427792735209218729089277822557186740386031274538236117601038891269780301272065533771896950243731751305216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073603244839278492570074963063837711667960556448063487239462917981737125072071882478968375953897845917931366739241972988664862736597339476416523012437593006198577168383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082E0LogY) * q11EdgeS000G026082E0LogP6) / ((1 : Rat) - (q11EdgeS000G026082E0LogY ^ 2))))) + ((q11EdgeS000G026082E0LogK : Rat) * L2.lo))) = N3.frac (1930478540646) 1099511627776 := root129_rdn_cert (1930478540646 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1082943943512111276097723547199717378163995427792735209218729089277822557186740386031274538236117601038891269780301272065533771896950243731751305216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930478540859 : Int)-1) * 1082943943512111276097723547199717378163995427792735209218729089277822557186740386031274538236117601038891269780301272065533771896950243731751305216000000000000000000000 < (1901389663455488035292442607147797375761558861593957270781637603764382754262848235171871829731840334804817643782939070726866434536497188057509555564204909564434543300989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135518472823981562553689128597427081706482417175283131658484134149624164959134509227244568927671367033434143612793208415854062860398480752573679074295861873571700670463 rfl
  have hInt119 : (1901389663455488035292442607147797375761558861593957270781637603764382754262848235171871829731840334804817643782939070726866434536497188057509555564204909564434543300989 : Int) * 1099511627776 ≤ (1930478540859 : Int) * 1082943943512111276097723547199717378163995427792735209218729089277822557186740386031274538236117601038891269780301272065533771896950243731751305216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 947425470688129713544034418602290296457513010617452077560244955128198392227605876804029969308446234005457126167508063649679709036551762979177626141704138126428299329536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082E0LogY) * q11EdgeS000G026082E0LogP6) / ((1 : Rat) - (q11EdgeS000G026082E0LogY ^ 2))))) + ((q11EdgeS000G026082E0LogUp - q11EdgeS000G026082E0LogDown) / q11EdgeS000G026082E0LogDown)) + ((q11EdgeS000G026082E0LogK : Rat) * L2.hi))) = N3.frac (1930478540859) 1099511627776 := root129_rup_cert (1930478540859 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G026082E0LogPositive.lo = N3.frac (965239270323) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G026082E0LogPositive.hi = N3.frac (1930478540859) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930478540646 : Int) * 549755813888 = (965239270323 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G026082E0LogY) * q11EdgeS000G026082E0LogP6) / ((1 : Rat) - (q11EdgeS000G026082E0LogY ^ 2))))) + ((q11EdgeS000G026082E0LogK : Rat) * L2.lo))) = q11EdgeS000G026082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930478540859 : Int) * 1099511627776 = (1930478540859 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G026082E0LogY * q11EdgeS000G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G026082E0LogY) * q11EdgeS000G026082E0LogP6) / ((1 : Rat) - (q11EdgeS000G026082E0LogY ^ 2))))) + ((q11EdgeS000G026082E0LogUp - q11EdgeS000G026082E0LogDown) / q11EdgeS000G026082E0LogDown)) + ((q11EdgeS000G026082E0LogK : Rat) * L2.hi))) = q11EdgeS000G026082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G026082E0LogValue : QI := ⟨((965239270323 : Rat) / 549755813888), ((1930478540859 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G026082E0LogValue_exact : logI q11EdgeS000G026082E0LogArgument = q11EdgeS000G026082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G026082E0LogArgument q11EdgeS000G026082E0LogK q11EdgeS000G026082E0LogPositive q11EdgeS000G026082E0LogValue q11EdgeS000G026082E0LogK_exact q11EdgeS000G026082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E0LogArgument = N3.frac (231705170555338257159302239905421139060161) (40033065183423689990269516606404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40033065183423689990269516606404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40033065183423689990269516606404024999999 rfl
  have hInt7 : (0 : Int) * 40033065183423689990269516606404025000000 < (231705170555338257159302239905421139060161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231705170555338257159302239905421139060160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G026082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082E0LogPositive.lo = N3.frac (965239270323) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G026082E0LogPositive.hi = N3.frac (1930478540859) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G026082E0LogValue.lo = N3.frac (965239270323) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G026082E0LogValue.hi = N3.frac (1930478540859) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (965239270323 : Int) * 549755813888 = (965239270323 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G026082E0LogPositive.lo = q11EdgeS000G026082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930478540859 : Int) * 1099511627776 = (1930478540859 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G026082E0LogPositive.hi = q11EdgeS000G026082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G026082E0AtanMagnitude : Rat := ((481267586588417798369 : Rat) / 9310244610000000000)
def q11EdgeS000G026082E0AtanReduced : Rat := ((9310244610000000000 : Rat) / 481267586588417798369)
def q11EdgeS000G026082E0AtanRatio : Rat := ((9310244610000000000 : Rat) / 481267586588417798369)
def q11EdgeS000G026082E0AtanDown : Rat := ((21270333783 : Rat) / 1099511627776)
def q11EdgeS000G026082E0AtanUp : Rat := ((2658791723 : Rat) / 137438953472)
def q11EdgeS000G026082E0AtanIndex : Nat := 0
theorem q11EdgeS000G026082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G026082E0AtanArgument = q11EdgeS000G026082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G026082E0AtanArgument = N3.frac (481267586588417798369) (9310244610000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (0 : Int) * 9310244610000000000 ≤ (481267586588417798369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481267586588417798369 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G026082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G026082E0AtanMagnitude = N3.frac (481267586588417798369) (9310244610000000000) := rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481267586588417798369 : Int) * 9310244610000000000 = (481267586588417798369 : Int) * 9310244610000000000 := rfl
  have hBridge11 : q11EdgeS000G026082E0AtanArgument = q11EdgeS000G026082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G026082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G026082E0AtanMagnitude = q11EdgeS000G026082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G026082E0AtanMagnitude = N3.frac (481267586588417798369) (9310244610000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt5 : (1 : Int) * 9310244610000000000 < (481267586588417798369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471957341978417798368 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G026082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9310244610000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (481267586588417798369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481267586588417798369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9310244610000000000 * (481267586588417798369 : Int) = (9310244610000000000 : Int) * 1 * (481267586588417798369 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G026082E0AtanMagnitude) = N3.frac (9310244610000000000) (481267586588417798369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G026082E0AtanReduced = N3.frac (9310244610000000000) (481267586588417798369) := rfl
  have hInt14 : (481267586588417798369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481267586588417798369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9310244610000000000 : Int) * 481267586588417798369 = (9310244610000000000 : Int) * 481267586588417798369 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G026082E0AtanMagnitude) = q11EdgeS000G026082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G026082E0AtanIndex_exact : atIdx q11EdgeS000G026082E0AtanReduced = q11EdgeS000G026082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G026082E0AtanReduced = N3.frac (9310244610000000000) (481267586588417798369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (481267586588417798369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481267586588417798368 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9310244610000000000 : Int) * 8 < (1 : Int) * 481267586588417798369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406785629708417798368 rfl
  have hBridge13 : q11EdgeS000G026082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G026082E0AtanIndex]
theorem q11EdgeS000G026082E0AtanRatio_exact : (q11EdgeS000G026082E0AtanReduced - (q11EdgeS000G026082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G026082E0AtanReduced * ((q11EdgeS000G026082E0AtanIndex : Rat) / 4)) = q11EdgeS000G026082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G026082E0AtanReduced = N3.frac (9310244610000000000) (481267586588417798369) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G026082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G026082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G026082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G026082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (481267586588417798369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481267586588417798369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9310244610000000000 : Int) * 1 - (0 : Int) * 481267586588417798369) * (481267586588417798369 : Int) = (9310244610000000000 : Int) * 481267586588417798369 * 1 := rfl
  have hBridge16 : (q11EdgeS000G026082E0AtanReduced - ((q11EdgeS000G026082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (9310244610000000000) (481267586588417798369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (481267586588417798369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9310244610000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 481267586588417798369 * 1 := rfl
  have hBridge22 : (q11EdgeS000G026082E0AtanReduced * ((q11EdgeS000G026082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G026082E0AtanReduced * ((q11EdgeS000G026082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481267586588417798369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481267586588417798369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9310244610000000000 : Int) * 1 * (481267586588417798369 : Int) = (9310244610000000000 : Int) * 481267586588417798369 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082E0AtanReduced - ((q11EdgeS000G026082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082E0AtanReduced * ((q11EdgeS000G026082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9310244610000000000) (481267586588417798369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G026082E0AtanRatio = N3.frac (9310244610000000000) (481267586588417798369) := rfl
  have hInt35 : (481267586588417798369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (481267586588417798369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9310244610000000000 : Int) * 481267586588417798369 = (9310244610000000000 : Int) * 481267586588417798369 := rfl
  have hBridge38 : ((q11EdgeS000G026082E0AtanReduced - ((q11EdgeS000G026082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G026082E0AtanReduced * ((q11EdgeS000G026082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G026082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G026082E0AtanDown_exact : rdn q11EdgeS000G026082E0AtanRatio = q11EdgeS000G026082E0AtanDown := by
  have hBridge1 : q11EdgeS000G026082E0AtanRatio = N3.frac (9310244610000000000) (481267586588417798369) := rfl
  have hInt2 : 0 < (481267586588417798369 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21270333783 : Int) * 481267586588417798369 ≤ (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459329474193377000073 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 < ((21270333783 : Int)+1) * 481267586588417798369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21938112395040798295 rfl
  have hBridge5 : (rdn q11EdgeS000G026082E0AtanRatio) = N3.frac (21270333783) 1099511627776 := root129_rdn_cert (21270333783 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21270333783 : Int) * 1099511627776 = (21270333783 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G026082E0AtanRatio) = q11EdgeS000G026082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G026082E0AtanUp_exact : rup q11EdgeS000G026082E0AtanRatio = q11EdgeS000G026082E0AtanUp := by
  have hBridge1 : q11EdgeS000G026082E0AtanRatio = N3.frac (9310244610000000000) (481267586588417798369) := rfl
  have hInt2 : 0 < (481267586588417798369 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21270333784 : Int)-1) * 481267586588417798369 < (9310244610000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459329474193377000072 rfl
  have hInt4 : (9310244610000000000 : Int) * 1099511627776 ≤ (21270333784 : Int) * 481267586588417798369 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21938112395040798296 rfl
  have hBridge5 : (rup q11EdgeS000G026082E0AtanRatio) = N3.frac (21270333784) 1099511627776 := root129_rup_cert (21270333784 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G026082E0AtanUp = N3.frac (2658791723) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21270333784 : Int) * 137438953472 = (2658791723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G026082E0AtanRatio) = q11EdgeS000G026082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G026082E0AtanH0 : Rat := ((994042212339832193945503651110743737600170682575586974573649031056669843984558757242065635564246684684281817512790772116077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G026082E0AtanH1 : Rat := ((822170403823066139776458031271889296997835540262415613075028784539425779279680861357034946325417641 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G026082E0AtanH2 : Rat := ((136010867308237747318688750663389474147990022050023540272910355498052503757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G026082E0AtanH3 : Rat := ((16071839975501238027983176405438121121991503452391 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G026082E0AtanH4 : Rat := ((13294112171867758841948135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G026082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G026082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G026082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G026082E0AtanP1 : Rat := ((452427099240231091089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G026082E0AtanP2 : Rat := ((204690280126929912319713018747811415205921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G026082E0AtanP3 : Rat := ((92607429680497221337337547833000692677843974458906607443137969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G026082E0AtanP4 : Rat := ((41898110778441038602306217295759570703436974901964442277798101471438373818833458241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G026082E0AtanP5 : Rat := ((18955840723135939704261098442670517707490024567332485743941573934307293181068749988835486149414548714449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G026082E0AtanP6 : Rat := ((8576136032028237682466012267794799800648219570239790242984041317094287406160019727303476835773610229467944769693625569444961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G026082E0AtanH6_exact : hsum (-q11EdgeS000G026082E0AtanDown ^ 2) 6 0 = q11EdgeS000G026082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge8 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (-452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G026082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G026082E0AtanH5_exact : hsum (-q11EdgeS000G026082E0AtanDown ^ 2) 5 1 = q11EdgeS000G026082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge8 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (-452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-452427099240231091089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH6)) = q11EdgeS000G026082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082E0AtanDown ^ 2) 5 0 q11EdgeS000G026082E0AtanH6 q11EdgeS000G026082E0AtanH5 q11EdgeS000G026082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1541325ea23d6ae1 : q11EdgeS000G026082E0AtanH4 = N3.frac (13294112171867758841948135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanH4_exact : hsum (-q11EdgeS000G026082E0AtanDown ^ 2) 4 2 = q11EdgeS000G026082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge8 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (-452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E0AtanH4 = N3.frac (13294112171867758841948135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1541325ea23d6ae1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-452427099240231091089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-452427099240231091089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH5) = N3.frac (-452427099240231091089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-452427099240231091089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294112171867758841948135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH5)) = N3.frac (13294112171867758841948135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294112171867758841948135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294112171867758841948135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH5)) = q11EdgeS000G026082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082E0AtanDown ^ 2) 4 1 q11EdgeS000G026082E0AtanH5 q11EdgeS000G026082E0AtanH4 q11EdgeS000G026082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d2d45f3edfeaee56 : q11EdgeS000G026082E0AtanH3 = N3.frac (16071839975501238027983176405438121121991503452391) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanH3_exact : hsum (-q11EdgeS000G026082E0AtanDown ^ 2) 3 3 = q11EdgeS000G026082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge8 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (-452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E0AtanH3 = N3.frac (16071839975501238027983176405438121121991503452391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d2d45f3edfeaee56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082E0AtanH4 = N3.frac (13294112171867758841948135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1541325ea23d6ae1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-452427099240231091089 : Int) * (13294112171867758841948135 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-668290734099153179622393491570299174822074335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH4) = N3.frac (-668290734099153179622393491570299174822074335) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-668290734099153179622393491570299174822074335 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16071839975501238027983176405438121121991503452391 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH4)) = N3.frac (16071839975501238027983176405438121121991503452391) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16071839975501238027983176405438121121991503452391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16071839975501238027983176405438121121991503452391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH4)) = q11EdgeS000G026082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082E0AtanDown ^ 2) 3 2 q11EdgeS000G026082E0AtanH4 q11EdgeS000G026082E0AtanH3 q11EdgeS000G026082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c06642af868568a7 : q11EdgeS000G026082E0AtanH2 = N3.frac (136010867308237747318688750663389474147990022050023540272910355498052503757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanH2_exact : hsum (-q11EdgeS000G026082E0AtanDown ^ 2) 2 4 = q11EdgeS000G026082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge8 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (-452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E0AtanH2 = N3.frac (136010867308237747318688750663389474147990022050023540272910355498052503757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c06642af868568a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082E0AtanH3 = N3.frac (16071839975501238027983176405438121121991503452391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d2d45f3edfeaee56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-452427099240231091089 : Int) * (16071839975501238027983176405438121121991503452391 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-7271335939569211845031378763050314145247601879823900490664400295843799 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH3) = N3.frac (-7271335939569211845031378763050314145247601879823900490664400295843799) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-7271335939569211845031378763050314145247601879823900490664400295843799 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136010867308237747318688750663389474147990022050023540272910355498052503757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH3)) = N3.frac (136010867308237747318688750663389474147990022050023540272910355498052503757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136010867308237747318688750663389474147990022050023540272910355498052503757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136010867308237747318688750663389474147990022050023540272910355498052503757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH3)) = q11EdgeS000G026082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082E0AtanDown ^ 2) 2 3 q11EdgeS000G026082E0AtanH3 q11EdgeS000G026082E0AtanH2 q11EdgeS000G026082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8056988413980324 : q11EdgeS000G026082E0AtanH1 = N3.frac (822170403823066139776458031271889296997835540262415613075028784539425779279680861357034946325417641) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanH1_exact : hsum (-q11EdgeS000G026082E0AtanDown ^ 2) 1 5 = q11EdgeS000G026082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge8 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (-452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E0AtanH1 = N3.frac (822170403823066139776458031271889296997835540262415613075028784539425779279680861357034946325417641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8056988413980324
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082E0AtanH2 = N3.frac (136010867308237747318688750663389474147990022050023540272910355498052503757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c06642af868568a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-452427099240231091089 : Int) * (136010867308237747318688750663389474147990022050023540272910355498052503757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-61535002161413981875108534462755708068566948298567784860744824042938381955250133935152381721373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH2) = N3.frac (-61535002161413981875108534462755708068566948298567784860744824042938381955250133935152381721373) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-61535002161413981875108534462755708068566948298567784860744824042938381955250133935152381721373 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822170403823066139776458031271889296997835540262415613075028784539425779279680861357034946325417641 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH2)) = N3.frac (822170403823066139776458031271889296997835540262415613075028784539425779279680861357034946325417641) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822170403823066139776458031271889296997835540262415613075028784539425779279680861357034946325417641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822170403823066139776458031271889296997835540262415613075028784539425779279680861357034946325417641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH2)) = q11EdgeS000G026082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082E0AtanDown ^ 2) 1 4 q11EdgeS000G026082E0AtanH2 q11EdgeS000G026082E0AtanH1 q11EdgeS000G026082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_548276957cd028d2 : q11EdgeS000G026082E0AtanH0 = N3.frac (994042212339832193945503651110743737600170682575586974573649031056669843984558757242065635564246684684281817512790772116077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanH0_exact : hsum (-q11EdgeS000G026082E0AtanDown ^ 2) 0 6 = q11EdgeS000G026082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge8 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (-452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G026082E0AtanH0 = N3.frac (994042212339832193945503651110743737600170682575586974573649031056669843984558757242065635564246684684281817512790772116077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_548276957cd028d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G026082E0AtanH1 = N3.frac (822170403823066139776458031271889296997835540262415613075028784539425779279680861357034946325417641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8056988413980324
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-452427099240231091089 : Int) * (822170403823066139776458031271889296997835540262415613075028784539425779279680861357034946325417641 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-123990723627613072025230110415834016766047663664077866154821211479490491925102690347825448606380418540903696717012833683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH1) = N3.frac (-123990723627613072025230110415834016766047663664077866154821211479490491925102690347825448606380418540903696717012833683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-123990723627613072025230110415834016766047663664077866154821211479490491925102690347825448606380418540903696717012833683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994042212339832193945503651110743737600170682575586974573649031056669843984558757242065635564246684684281817512790772116077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH1)) = N3.frac (994042212339832193945503651110743737600170682575586974573649031056669843984558757242065635564246684684281817512790772116077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994042212339832193945503651110743737600170682575586974573649031056669843984558757242065635564246684684281817512790772116077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994042212339832193945503651110743737600170682575586974573649031056669843984558757242065635564246684684281817512790772116077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G026082E0AtanDown ^ 2)) * q11EdgeS000G026082E0AtanH1)) = q11EdgeS000G026082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G026082E0AtanDown ^ 2) 0 5 q11EdgeS000G026082E0AtanH1 q11EdgeS000G026082E0AtanH0 q11EdgeS000G026082E0AtanH1_exact hBridge33
theorem q11EdgeS000G026082E0AtanP0_exact : (q11EdgeS000G026082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G026082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G026082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G026082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5c786cceeb78d482 : q11EdgeS000G026082E0AtanP1 = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanP1_exact : (q11EdgeS000G026082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G026082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G026082E0AtanP1 = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5c786cceeb78d482
  have hBridge2 : q11EdgeS000G026082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge10 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (452427099240231091089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E0AtanP0 * (q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (452427099240231091089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (452427099240231091089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082E0AtanP0 * (q11EdgeS000G026082E0AtanDown ^ 2)) = q11EdgeS000G026082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E0AtanDown ^ 2) 0 q11EdgeS000G026082E0AtanP0 q11EdgeS000G026082E0AtanP1 q11EdgeS000G026082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b620b79160f567b8 : q11EdgeS000G026082E0AtanP2 = N3.frac (204690280126929912319713018747811415205921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanP2_exact : (q11EdgeS000G026082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G026082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G026082E0AtanP2 = N3.frac (204690280126929912319713018747811415205921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b620b79160f567b8
  have hBridge2 : q11EdgeS000G026082E0AtanP1 = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5c786cceeb78d482
  have hBridge3 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge10 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (452427099240231091089 : Int) * (452427099240231091089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (204690280126929912319713018747811415205921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E0AtanP1 * (q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (204690280126929912319713018747811415205921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204690280126929912319713018747811415205921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (204690280126929912319713018747811415205921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082E0AtanP1 * (q11EdgeS000G026082E0AtanDown ^ 2)) = q11EdgeS000G026082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E0AtanDown ^ 2) 1 q11EdgeS000G026082E0AtanP1 q11EdgeS000G026082E0AtanP2 q11EdgeS000G026082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a1156c40667676d9 : q11EdgeS000G026082E0AtanP3 = N3.frac (92607429680497221337337547833000692677843974458906607443137969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanP3_exact : (q11EdgeS000G026082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G026082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G026082E0AtanP3 = N3.frac (92607429680497221337337547833000692677843974458906607443137969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1156c40667676d9
  have hBridge2 : q11EdgeS000G026082E0AtanP2 = N3.frac (204690280126929912319713018747811415205921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b620b79160f567b8
  have hBridge3 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge10 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204690280126929912319713018747811415205921 : Int) * (452427099240231091089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (92607429680497221337337547833000692677843974458906607443137969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E0AtanP2 * (q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (92607429680497221337337547833000692677843974458906607443137969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92607429680497221337337547833000692677843974458906607443137969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (92607429680497221337337547833000692677843974458906607443137969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082E0AtanP2 * (q11EdgeS000G026082E0AtanDown ^ 2)) = q11EdgeS000G026082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E0AtanDown ^ 2) 2 q11EdgeS000G026082E0AtanP2 q11EdgeS000G026082E0AtanP3 q11EdgeS000G026082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9da412086514e7fb : q11EdgeS000G026082E0AtanP4 = N3.frac (41898110778441038602306217295759570703436974901964442277798101471438373818833458241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanP4_exact : (q11EdgeS000G026082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G026082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G026082E0AtanP4 = N3.frac (41898110778441038602306217295759570703436974901964442277798101471438373818833458241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9da412086514e7fb
  have hBridge2 : q11EdgeS000G026082E0AtanP3 = N3.frac (92607429680497221337337547833000692677843974458906607443137969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1156c40667676d9
  have hBridge3 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge10 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92607429680497221337337547833000692677843974458906607443137969 : Int) * (452427099240231091089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (41898110778441038602306217295759570703436974901964442277798101471438373818833458241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E0AtanP3 * (q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (41898110778441038602306217295759570703436974901964442277798101471438373818833458241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41898110778441038602306217295759570703436974901964442277798101471438373818833458241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (41898110778441038602306217295759570703436974901964442277798101471438373818833458241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082E0AtanP3 * (q11EdgeS000G026082E0AtanDown ^ 2)) = q11EdgeS000G026082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E0AtanDown ^ 2) 3 q11EdgeS000G026082E0AtanP3 q11EdgeS000G026082E0AtanP4 q11EdgeS000G026082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7d0294b5ac7f0dee : q11EdgeS000G026082E0AtanP5 = N3.frac (18955840723135939704261098442670517707490024567332485743941573934307293181068749988835486149414548714449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanP5_exact : (q11EdgeS000G026082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G026082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G026082E0AtanP5 = N3.frac (18955840723135939704261098442670517707490024567332485743941573934307293181068749988835486149414548714449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d0294b5ac7f0dee
  have hBridge2 : q11EdgeS000G026082E0AtanP4 = N3.frac (41898110778441038602306217295759570703436974901964442277798101471438373818833458241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9da412086514e7fb
  have hBridge3 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge10 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41898110778441038602306217295759570703436974901964442277798101471438373818833458241 : Int) * (452427099240231091089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18955840723135939704261098442670517707490024567332485743941573934307293181068749988835486149414548714449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E0AtanP4 * (q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (18955840723135939704261098442670517707490024567332485743941573934307293181068749988835486149414548714449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18955840723135939704261098442670517707490024567332485743941573934307293181068749988835486149414548714449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18955840723135939704261098442670517707490024567332485743941573934307293181068749988835486149414548714449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082E0AtanP4 * (q11EdgeS000G026082E0AtanDown ^ 2)) = q11EdgeS000G026082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E0AtanDown ^ 2) 4 q11EdgeS000G026082E0AtanP4 q11EdgeS000G026082E0AtanP5 q11EdgeS000G026082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7385587f6b336bad : q11EdgeS000G026082E0AtanP6 = N3.frac (8576136032028237682466012267794799800648219570239790242984041317094287406160019727303476835773610229467944769693625569444961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanP6_exact : (q11EdgeS000G026082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G026082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G026082E0AtanP6 = N3.frac (8576136032028237682466012267794799800648219570239790242984041317094287406160019727303476835773610229467944769693625569444961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7385587f6b336bad
  have hBridge2 : q11EdgeS000G026082E0AtanP5 = N3.frac (18955840723135939704261098442670517707490024567332485743941573934307293181068749988835486149414548714449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d0294b5ac7f0dee
  have hBridge3 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21270333783 : Int) * (21270333783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (452427099240231091089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G026082E0AtanDown ^ 2) = (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanDown) := pow_two q11EdgeS000G026082E0AtanDown
  have hBridge10 : (q11EdgeS000G026082E0AtanDown ^ 2) = N3.frac (452427099240231091089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18955840723135939704261098442670517707490024567332485743941573934307293181068749988835486149414548714449 : Int) * (452427099240231091089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8576136032028237682466012267794799800648219570239790242984041317094287406160019727303476835773610229467944769693625569444961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G026082E0AtanP5 * (q11EdgeS000G026082E0AtanDown ^ 2)) = N3.frac (8576136032028237682466012267794799800648219570239790242984041317094287406160019727303476835773610229467944769693625569444961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8576136032028237682466012267794799800648219570239790242984041317094287406160019727303476835773610229467944769693625569444961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8576136032028237682466012267794799800648219570239790242984041317094287406160019727303476835773610229467944769693625569444961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G026082E0AtanP5 * (q11EdgeS000G026082E0AtanDown ^ 2)) = q11EdgeS000G026082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G026082E0AtanDown ^ 2) 5 q11EdgeS000G026082E0AtanP5 q11EdgeS000G026082E0AtanP6 q11EdgeS000G026082E0AtanP5_exact hBridge19
def q11EdgeS000G026082E0AtanSeries : QI := ⟨((332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553 : Rat) / (5005 * 2 ^ 520)), ((332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G026082E0AtanShifted : QI := ⟨((332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553 : Rat) / (5005 * 2 ^ 520)), ((332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G026082E0AtanPositive : QI := ⟨((508359177513436911450813656208272669308264184532910341849816233153356600423425277407667602666089109391561784805214537703982821034390831552845771752721630206367707638063531173 : Rat) / (95462799072265625 * 2 ^ 520)), ((508359177513734922307067619357208860516439768565986517002183210957739142420283333782314262841552026761759971759796237746710499897493657167067662305681508141454813055868107611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G026082E0AtanValue : QI := ⟨((852920572597 : Rat) / 549755813888), ((426460286299 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c78087195681153f : q11EdgeS000G026082E0AtanSeries.lo = N3.frac (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c154e410ae72d5d : q11EdgeS000G026082E0AtanSeries.hi = N3.frac (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanSeries_exact : atser q11EdgeS000G026082E0AtanRatio = q11EdgeS000G026082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G026082E0AtanRatio q11EdgeS000G026082E0AtanDown q11EdgeS000G026082E0AtanUp q11EdgeS000G026082E0AtanH0 q11EdgeS000G026082E0AtanP6 q11EdgeS000G026082E0AtanSeries
    q11EdgeS000G026082E0AtanDown_exact q11EdgeS000G026082E0AtanUp_exact q11EdgeS000G026082E0AtanH0_exact q11EdgeS000G026082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E0AtanDown = N3.frac (21270333783) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G026082E0AtanUp = N3.frac (2658791723) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G026082E0AtanH0 = N3.frac (994042212339832193945503651110743737600170682575586974573649031056669843984558757242065635564246684684281817512790772116077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_548276957cd028d2
  have hBridge7 : q11EdgeS000G026082E0AtanP6 = N3.frac (8576136032028237682466012267794799800648219570239790242984041317094287406160019727303476835773610229467944769693625569444961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7385587f6b336bad
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21270333783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21270333783 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G026082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (21270333783 : Int) * (994042212339832193945503651110743737600170682575586974573649031056669843984558757242065635564246684684281817512790772116077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (21143609650859992191430054371170697996132597816153677076328649006869900769982099464514404596845562524185828232134954594751247010529291 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanH0) = N3.frac (21143609650859992191430054371170697996132597816153677076328649006869900769982099464514404596845562524185828232134954594751247010529291) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21270333783 : Int) * (8576136032028237682466012267794799800648219570239790242984041317094287406160019727303476835773610229467944769693625569444961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (182417275969653793987310447488968173111449490023673151816177232756858436811556909909609590833313364603726407750392478509517766517417463 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanP6) = N3.frac (182417275969653793987310447488968173111449490023673151816177232756858436811556909909609590833313364603726407750392478509517766517417463) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (182417275969653793987310447488968173111449490023673151816177232756858436811556909909609590833313364603726407750392478509517766517417463 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (182417275969653793987310447488968173111449490023673151816177232756858436811556909909609590833313364603726407750392478509517766517417463 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanP6) / (13 : Rat)) = N3.frac (182417275969653793987310447488968173111449490023673151816177232756858436811556909909609590833313364603726407750392478509517766517417463) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((21143609650859992191430054371170697996132597816153677076328649006869900769982099464514404596845562524185828232134954594751247010529291 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (182417275969653793987310447488968173111449490023673151816177232756858436811556909909609590833313364603726407750392478509517766517417463 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanH0) - ((q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanP6) / (13 : Rat))) = N3.frac (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((21143609650859992191430054371170697996132597816153677076328649006869900769982099464514404596845562524185828232134954594751247010529291 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (182417275969653793987310447488968173111449490023673151816177232756858436811556909909609590833313364603726407750392478509517766517417463 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (332293723148110093036955609083635706094916082713438338146693429053765392766704408169107855539619702233067874485962896639941176659987188756772813847670371539063 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanH0) + ((q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanP6) / (13 : Rat))) = N3.frac (332293723148110093036955609083635706094916082713438338146693429053765392766704408169107855539619702233067874485962896639941176659987188756772813847670371539063) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2658791723 : Int) * 1099511627776 - (21270333783 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G026082E0AtanUp - q11EdgeS000G026082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((332293723148110093036955609083635706094916082713438338146693429053765392766704408169107855539619702233067874485962896639941176659987188756772813847670371539063 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanH0) + ((q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G026082E0AtanUp - q11EdgeS000G026082E0AtanDown)) = N3.frac (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G026082E0AtanSeries.lo = N3.frac (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c78087195681153f
  have hBridge52 : q11EdgeS000G026082E0AtanSeries.hi = N3.frac (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c154e410ae72d5d
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanH0) - ((q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanP6) / (13 : Rat))) = q11EdgeS000G026082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanH0) + ((q11EdgeS000G026082E0AtanDown * q11EdgeS000G026082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G026082E0AtanUp - q11EdgeS000G026082E0AtanDown)) = q11EdgeS000G026082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c2533f595577574 : q11EdgeS000G026082E0AtanShifted.lo = N3.frac (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28a106581347b36a : q11EdgeS000G026082E0AtanShifted.hi = N3.frac (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanShifted_exact : atanS q11EdgeS000G026082E0AtanReduced = q11EdgeS000G026082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G026082E0AtanReduced q11EdgeS000G026082E0AtanRatio q11EdgeS000G026082E0AtanIndex q11EdgeS000G026082E0AtanSeries q11EdgeS000G026082E0AtanShifted
    q11EdgeS000G026082E0AtanIndex_exact q11EdgeS000G026082E0AtanRatio_exact q11EdgeS000G026082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E0AtanSeries.lo = N3.frac (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c78087195681153f
  have hBridge5 : q11EdgeS000G026082E0AtanSeries.hi = N3.frac (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c154e410ae72d5d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G026082E0AtanSeries.lo) = N3.frac (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G026082E0AtanSeries.hi) = N3.frac (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G026082E0AtanShifted.lo = N3.frac (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c2533f595577574
  have hBridge17 : q11EdgeS000G026082E0AtanShifted.hi = N3.frac (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28a106581347b36a
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G026082E0AtanSeries.lo) = q11EdgeS000G026082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G026082E0AtanSeries.hi) = q11EdgeS000G026082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G026082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ea57984a083548a4 : q11EdgeS000G026082E0AtanPositive.lo = N3.frac (508359177513436911450813656208272669308264184532910341849816233153356600423425277407667602666089109391561784805214537703982821034390831552845771752721630206367707638063531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30880a92c0107415 : q11EdgeS000G026082E0AtanPositive.hi = N3.frac (508359177513734922307067619357208860516439768565986517002183210957739142420283333782314262841552026761759971759796237746710499897493657167067662305681508141454813055868107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G026082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G026082E0AtanPositive_exact : atanP q11EdgeS000G026082E0AtanMagnitude = q11EdgeS000G026082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G026082E0AtanMagnitude q11EdgeS000G026082E0AtanReduced q11EdgeS000G026082E0AtanShifted q11EdgeS000G026082E0AtanPositive
    q11EdgeS000G026082E0AtanReduced_exact q11EdgeS000G026082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E0AtanMagnitude = N3.frac (481267586588417798369) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (1 : Int) * 9310244610000000000 < (481267586588417798369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471957341978417798368 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G026082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G026082E0AtanShifted.lo = N3.frac (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c2533f595577574
  have hBridge24 : q11EdgeS000G026082E0AtanShifted.hi = N3.frac (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28a106581347b36a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (332293723163734444531287150201700600230030880073710071850731609663815473349629393721900782468321834278900651801617830430203816807578905875047651715628353869943 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508359177513436911450813656208272669308264184532910341849816233153356600423425277407667602666089109391561784805214537703982821034390831552845771752721630206367707638063531173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082E0AtanShifted.hi) = N3.frac (508359177513436911450813656208272669308264184532910341849816233153356600423425277407667602666089109391561784805214537703982821034390831552845771752721630206367707638063531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (332293723148110093036815147781139072673545853668871832653397612946447164439805951699885074543274803412437475101021245349196307326019386548320485167451960092553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508359177513734922307067619357208860516439768565986517002183210957739142420283333782314262841552026761759971759796237746710499897493657167067662305681508141454813055868107611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082E0AtanShifted.lo) = N3.frac (508359177513734922307067619357208860516439768565986517002183210957739142420283333782314262841552026761759971759796237746710499897493657167067662305681508141454813055868107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G026082E0AtanPositive.lo = N3.frac (508359177513436911450813656208272669308264184532910341849816233153356600423425277407667602666089109391561784805214537703982821034390831552845771752721630206367707638063531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea57984a083548a4
  have hBridge46 : q11EdgeS000G026082E0AtanPositive.hi = N3.frac (508359177513734922307067619357208860516439768565986517002183210957739142420283333782314262841552026761759971759796237746710499897493657167067662305681508141454813055868107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30880a92c0107415
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (508359177513436911450813656208272669308264184532910341849816233153356600423425277407667602666089109391561784805214537703982821034390831552845771752721630206367707638063531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508359177513436911450813656208272669308264184532910341849816233153356600423425277407667602666089109391561784805214537703982821034390831552845771752721630206367707638063531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G026082E0AtanShifted.hi) = q11EdgeS000G026082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (508359177513734922307067619357208860516439768565986517002183210957739142420283333782314262841552026761759971759796237746710499897493657167067662305681508141454813055868107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508359177513734922307067619357208860516439768565986517002183210957739142420283333782314262841552026761759971759796237746710499897493657167067662305681508141454813055868107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G026082E0AtanShifted.lo) = q11EdgeS000G026082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G026082E0AtanValue_exact : atanI q11EdgeS000G026082E0AtanArgument = q11EdgeS000G026082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G026082E0AtanArgument q11EdgeS000G026082E0AtanMagnitude q11EdgeS000G026082E0AtanPositive q11EdgeS000G026082E0AtanValue
    q11EdgeS000G026082E0AtanMagnitude_exact q11EdgeS000G026082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E0AtanArgument = N3.frac (481267586588417798369) (9310244610000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9310244610000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9310244609999999999 rfl
  have hInt7 : (0 : Int) * 9310244610000000000 ≤ (481267586588417798369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481267586588417798369 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G026082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G026082E0AtanPositive.lo = N3.frac (508359177513436911450813656208272669308264184532910341849816233153356600423425277407667602666089109391561784805214537703982821034390831552845771752721630206367707638063531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea57984a083548a4
  have hBridge10 : q11EdgeS000G026082E0AtanPositive.hi = N3.frac (508359177513734922307067619357208860516439768565986517002183210957739142420283333782314262841552026761759971759796237746710499897493657167067662305681508141454813055868107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30880a92c0107415
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1705841145194 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (508359177513436911450813656208272669308264184532910341849816233153356600423425277407667602666089109391561784805214537703982821034390831552845771752721630206367707638063531173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 259624119151117645060474707439808304953473244911062325279317708399969660058302456519705166556263031038549771635625657861974104593524808475165085619008731128901416527748661248 rfl
  have hInt13 : (508359177513436911450813656208272669308264184532910341849816233153356600423425277407667602666089109391561784805214537703982821034390831552845771752721630206367707638063531173 : Int) * 1099511627776 < ((1705841145194 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 68042280699286156127845581212634370183412623897848460147959757546453332961805466424110169685559975092253985445543105246048542786718319369473099992687806471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G026082E0AtanPositive.lo) = N3.frac (1705841145194) 1099511627776 := root129_rdn_cert (1705841145194 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1705841145196 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (508359177513734922307067619357208860516439768565986517002183210957739142420283333782314262841552026761759971759796237746710499897493657167067662305681508141454813055868107611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 259624120955428415410104736846082109243647742485252124858351500015629709145517159941035882346833755063839209715335832614328314371459578167559023233201135807319828135344603135 rfl
  have hInt17 : (508359177513734922307067619357208860516439768565986517002183210957739142420283333782314262841552026761759971759796237746710499897493657167067662305681508141454813055868107611 : Int) * 1099511627776 ≤ (1705841145196 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 68042278894975385778215551806360565893238126323658660568925965930793283874590763002779453894989251066964547365832930493694333008783549677079162378495401792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G026082E0AtanPositive.hi) = N3.frac (1705841145196) 1099511627776 := root129_rup_cert (1705841145196 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G026082E0AtanValue.lo = N3.frac (852920572597) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G026082E0AtanValue.hi = N3.frac (426460286299) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705841145194 : Int) * 549755813888 = (852920572597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G026082E0AtanPositive.lo) = q11EdgeS000G026082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705841145196 : Int) * 274877906944 = (426460286299 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G026082E0AtanPositive.hi) = q11EdgeS000G026082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G026082E0 : EV := ⟨⟨((-121797507411 : Rat) / 549755813888), ((-243595014565 : Rat) / 1099511627776)⟩, ⟨((965239270323 : Rat) / 1099511627776), ((1930478540859 : Rat) / 2199023255552)⟩, ⟨((852920572597 : Rat) / 549755813888), ((426460286299 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G026082E0AtU_exact : edge q11EdgeS000G026082E0U q11EdgeS000G026082Y = q11EdgeS000G026082E0 := by
  refine q11Edge082_exact q11EdgeS000G026082E0U q11EdgeS000G026082Y q11EdgeS000G026082E0LogArgument q11EdgeS000G026082E0AtanArgument q11EdgeS000G026082E0LogValue q11EdgeS000G026082E0AtanValue q11EdgeS000G026082E0
    q11EdgeS000G026082E0LogArgument_exact q11EdgeS000G026082E0AtanArgument_exact q11EdgeS000G026082E0LogValue_exact q11EdgeS000G026082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G026082E0U = N3.frac (481267586588417798369) (200082645882704405000) := rfl
  have hBridge5 : q11EdgeS000G026082Y = N3.frac (1862048922000000) (40016529176540881) := rfl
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
  have hInt17 : 0 < (200082645882704405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200082645882704404999 rfl
  have hInt18 : (0 : Int) * 200082645882704405000 ≤ (481267586588417798369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481267586588417798369 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G026082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40016529176540881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40016529176540880 rfl
  have hInt22 : (0 : Int) * 40016529176540881 ≤ (1862048922000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1862048922000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G026082E0LogValue.lo = N3.frac (965239270323) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G026082E0LogValue.hi = N3.frac (1930478540859) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (965239270323 : Int) * (1099511627776 : Int) = (965239270323 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.lo) = N3.frac (965239270323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930478540859 : Int) * (2199023255552 : Int) = (1930478540859 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.hi) = N3.frac (1930478540859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G026082E0AtanValue.lo = N3.frac (852920572597) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G026082E0AtanValue.hi = N3.frac (426460286299) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((965239270323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134272357453 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134272357453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (481267586588417798369 : Int) * (-134272357453 : Int) * (219993195664221304706595553280000 : Int) = (-64620933416942663412309648394157 : Int) * 200082645882704405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.lo) - (1 : Rat))) = N3.frac (-64620933416942663412309648394157) (219993195664221304706595553280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171869684112672894302027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1862048922000000 : Int) * (852920572597 : Int) * (171869684112672894302027776 : Int) = (12407654943405207737765625 : Int) * 40016529176540881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G026082Y * q11EdgeS000G026082E0AtanValue.lo) = N3.frac (12407654943405207737765625) (171869684112672894302027776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171869684112672894302027776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219993195664221304706595553280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-64620933416942663412309648394157 : Int) * 171869684112672894302027776 + (12407654943405207737765625 : Int) * 219993195664221304706595553280000) * (219993195664221304706595553280000 : Int) = (-48739135089383997507969648394157 : Int) * 219993195664221304706595553280000 * 171869684112672894302027776 := rfl
  have hBridge57 : ((q11EdgeS000G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082E0AtanValue.lo)) = N3.frac (-48739135089383997507969648394157) (219993195664221304706595553280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930478540859 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268544714693 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268544714693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200082645882704405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (481267586588417798369 : Int) * (-268544714693 : Int) * (439986391328442609413191106560000 : Int) = (-129241866731375330881286305735717 : Int) * 200082645882704405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.hi) - (1 : Rat))) = N3.frac (-129241866731375330881286305735717) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40016529176540881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85934842056336447151013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1862048922000000 : Int) * (426460286299 : Int) * (85934842056336447151013888 : Int) = (6203827471709877497484375 : Int) * 40016529176540881 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G026082Y * q11EdgeS000G026082E0AtanValue.hi) = N3.frac (6203827471709877497484375) (85934842056336447151013888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85934842056336447151013888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439986391328442609413191106560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-129241866731375330881286305735717 : Int) * 85934842056336447151013888 + (6203827471709877497484375 : Int) * 439986391328442609413191106560000) * (439986391328442609413191106560000 : Int) = (-97478270076220758094166305735717 : Int) * 439986391328442609413191106560000 * 85934842056336447151013888 := rfl
  have hBridge77 : ((q11EdgeS000G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082E0AtanValue.hi)) = N3.frac (-97478270076220758094166305735717) (439986391328442609413191106560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219993195664221304706595553280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-243595014822 : Int) * 219993195664221304706595553280000 ≤ (-48739135089383997507969648394157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42176497977686523738943198855168 rfl
  have hInt80 : (-48739135089383997507969648394157 : Int) * 1099511627776 < ((-243595014822 : Int)+1) * 219993195664221304706595553280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177816697686534780967652354424831 rfl
  have hBridge81 : (rdn ((q11EdgeS000G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082E0AtanValue.lo))) = N3.frac (-243595014822) 1099511627776 := root129_rdn_cert (-243595014822 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439986391328442609413191106560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-243595014565 : Int)-1) * 439986391328442609413191106560000 < (-97478270076220758094166305735717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199716207663814005894174220484607 rfl
  have hInt84 : (-97478270076220758094166305735717 : Int) * 1099511627776 ≤ (-243595014565 : Int) * 439986391328442609413191106560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240270183664628603519016886075392 rfl
  have hBridge85 : (rup ((q11EdgeS000G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082E0AtanValue.hi))) = N3.frac (-243595014565) 1099511627776 := root129_rup_cert (-243595014565 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G026082E0.g.lo = N3.frac (-121797507411) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-243595014822 : Int) * 549755813888 = (-121797507411 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082E0AtanValue.lo))) = q11EdgeS000G026082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G026082E0.g.hi = N3.frac (-243595014565) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-243595014565 : Int) * 1099511627776 = (-243595014565 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G026082Y * q11EdgeS000G026082E0AtanValue.hi))) = q11EdgeS000G026082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G026082E0.l.lo = N3.frac (965239270323) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965239270323 : Int) * 1099511627776 = (965239270323 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.lo) = q11EdgeS000G026082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G026082E0.l.hi = N3.frac (1930478540859) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930478540859 : Int) * 2199023255552 = (1930478540859 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G026082E0LogValue.hi) = q11EdgeS000G026082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G026082E0.a.lo = N3.frac (852920572597) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (852920572597 : Int) * 549755813888 = (852920572597 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G026082E0AtanValue.lo = q11EdgeS000G026082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G026082E0.a.hi = N3.frac (426460286299) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (426460286299 : Int) * 274877906944 = (426460286299 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G026082E0AtanValue.hi = q11EdgeS000G026082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G026082E0_exact : edge (q11EdgeS000G026082X) q11EdgeS000G026082Y = q11EdgeS000G026082E0 := by
  rw [q11EdgeS000G026082E0U_exact]
  exact q11EdgeS000G026082E0AtU_exact

end Li2Lean.P0.Q11Data
end
