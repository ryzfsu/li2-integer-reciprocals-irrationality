/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G037.Coordinates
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
def q11EdgeS000G037082E0U : Rat := ((3007844596103591981881 : Rat) / 1251034646447456845000)
def q11EdgeS000G037082E0LogArgument : Rat := ((9053911351103465932870747828862033432298161 : Rat) / 1565087686611913347569921368137354025000000)
def q11EdgeS000G037082E0AtanArgument : Rat := ((3007844596103591981881 : Rat) / 82354336825000000000)
theorem q11EdgeS000G037082E0U_exact : q11EdgeS000G037082X = q11EdgeS000G037082E0U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082E0U = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007844596103591981881 : Int) * 1251034646447456845000 = (3007844596103591981881 : Int) * 1251034646447456845000 := rfl
  have hBridge6 : q11EdgeS000G037082X = q11EdgeS000G037082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G037082E0LogArgument_exact : q11EdgeS000G037082E0U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082E0LogArgument := by
  have hBridge1 : q11EdgeS000G037082E0U = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hInt2 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007844596103591981881 : Int) * (3007844596103591981881 : Int) * (1565087686611913347569921368137354025000000 : Int) = (9047129114309580381790122828862033432298161 : Int) * 1251034646447456845000 * 1251034646447456845000 := rfl
  have hBridge6 : (q11EdgeS000G037082E0U * q11EdgeS000G037082E0U) = N3.frac (9047129114309580381790122828862033432298161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0U ^ 2) = (q11EdgeS000G037082E0U * q11EdgeS000G037082E0U) := pow_two q11EdgeS000G037082E0U
  have hBridge8 : (q11EdgeS000G037082E0U ^ 2) = N3.frac (9047129114309580381790122828862033432298161) (1565087686611913347569921368137354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt10 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16470867365000000 : Int) * (16470867365000000 : Int) * (62603507464476533902796854725494161 : Int) = (271289471755422043225000000000000 : Int) * 250206929289491369 * 250206929289491369 := rfl
  have hBridge14 : (q11EdgeS000G037082Y * q11EdgeS000G037082Y) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G037082Y ^ 2) = (q11EdgeS000G037082Y * q11EdgeS000G037082Y) := pow_two q11EdgeS000G037082Y
  have hBridge16 : (q11EdgeS000G037082Y ^ 2) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := hBridge15.trans hBridge14
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9047129114309580381790122828862033432298161 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 1565087686611913347569921368137354025000000) * (1565087686611913347569921368137354025000000 : Int) = (9053911351103465932870747828862033432298161 : Int) * 1565087686611913347569921368137354025000000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082E0U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (9053911351103465932870747828862033432298161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082E0LogArgument = N3.frac (9053911351103465932870747828862033432298161) (1565087686611913347569921368137354025000000) := rfl
  have hInt23 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9053911351103465932870747828862033432298161 : Int) * 1565087686611913347569921368137354025000000 = (9053911351103465932870747828862033432298161 : Int) * 1565087686611913347569921368137354025000000 := rfl
  have hBridge26 : ((q11EdgeS000G037082E0U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082E0AtanArgument_exact : q11EdgeS000G037082E0U / q11EdgeS000G037082Y = q11EdgeS000G037082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G037082E0U = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007844596103591981881 : Int) * 250206929289491369 * (82354336825000000000 : Int) = (3007844596103591981881 : Int) * 1251034646447456845000 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082E0U / q11EdgeS000G037082Y) = N3.frac (3007844596103591981881) (82354336825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082E0AtanArgument = N3.frac (3007844596103591981881) (82354336825000000000) := rfl
  have hInt10 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007844596103591981881 : Int) * 82354336825000000000 = (3007844596103591981881 : Int) * 82354336825000000000 := rfl
  have hBridge13 : (q11EdgeS000G037082E0U / q11EdgeS000G037082Y) = q11EdgeS000G037082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082E0LogK : Int := 3
def q11EdgeS000G037082E0LogDown : Rat := ((795073727541 : Rat) / 1099511627776)
def q11EdgeS000G037082E0LogUp : Rat := ((397536863771 : Rat) / 549755813888)
def q11EdgeS000G037082E0LogY : Rat := ((-304437900235 : Rat) / 1894585355317)
theorem q11EdgeS000G037082E0LogK_exact : logRed q11EdgeS000G037082E0LogArgument = q11EdgeS000G037082E0LogK := by
  have hBridge1 : q11EdgeS000G037082E0LogArgument = N3.frac (9053911351103465932870747828862033432298161) (1565087686611913347569921368137354025000000) := rfl
  have hInt2 : (1565087686611913347569921368137354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (555986681373023740626396900366981457351441 : Int) * 9053911351103465932870747828862033432298161 + (-3216339997181119100890846723656049519355635 : Int) * 1565087686611913347569921368137354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082E0LogArgument.num = (9053911351103465932870747828862033432298161 : Int) ∧ q11EdgeS000G037082E0LogArgument.den = (1565087686611913347569921368137354025000000 : Nat) := N3.canonical hInt2 (555986681373023740626396900366981457351441) (-3216339997181119100890846723656049519355635) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9053911351103465932870747828862033432298161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9053911351103465932870747828862033432298161 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9053911351103465932870747828862033432298161 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565087686611913347569921368137354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565087686611913347569921368137354025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565087686611913347569921368137354025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6260350746447653390279685472549416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9053911351103465932870747828862033432298161 : Int) * 1 * (6260350746447653390279685472549416100000000 : Int) = (9053911351103465932870747828862033432298161 : Int) * 1565087686611913347569921368137354025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082E0LogArgument / pow2z (2 : Int)) = N3.frac (9053911351103465932870747828862033432298161) (6260350746447653390279685472549416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6260350746447653390279685472549416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6260350746447653390279685472549416099999999 rfl
  have hInt41 : (4 : Int) * 6260350746447653390279685472549416100000000 < (9053911351103465932870747828862033432298161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2120331067519784237493501596388435896894482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G037082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G037082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9053911351103465932870747828862033432298161 : Int) - (Nat.log2 1565087686611913347569921368137354025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G037082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G037082E0LogDown_exact : rdn (q11EdgeS000G037082E0LogArgument / pow2z q11EdgeS000G037082E0LogK) = q11EdgeS000G037082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G037082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G037082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E0LogArgument = N3.frac (9053911351103465932870747828862033432298161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12520701492895306780559370945098832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9053911351103465932870747828862033432298161 : Int) * 1 * (12520701492895306780559370945098832200000000 : Int) = (9053911351103465932870747828862033432298161 : Int) * 1565087686611913347569921368137354025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E0LogArgument / pow2z q11EdgeS000G037082E0LogK) = N3.frac (9053911351103465932870747828862033432298161) (12520701492895306780559370945098832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12520701492895306780559370945098832200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795073727541 : Int) * 12520701492895306780559370945098832200000000 ≤ (9053911351103465932870747828862033432298161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6940191162007119548651670971405673481319936 rfl
  have hInt18 : (9053911351103465932870747828862033432298161 : Int) * 1099511627776 < ((795073727541 : Int)+1) * 12520701492895306780559370945098832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5580510330888187231907699973693158718680063 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082E0LogArgument / pow2z q11EdgeS000G037082E0LogK)) = N3.frac (795073727541) 1099511627776 := root129_rdn_cert (795073727541 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082E0LogDown = N3.frac (795073727541) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795073727541 : Int) * 1099511627776 = (795073727541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082E0LogArgument / pow2z q11EdgeS000G037082E0LogK)) = q11EdgeS000G037082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082E0LogUp_exact : rup (q11EdgeS000G037082E0LogArgument / pow2z q11EdgeS000G037082E0LogK) = q11EdgeS000G037082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G037082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G037082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E0LogArgument = N3.frac (9053911351103465932870747828862033432298161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12520701492895306780559370945098832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9053911351103465932870747828862033432298161 : Int) * 1 * (12520701492895306780559370945098832200000000 : Int) = (9053911351103465932870747828862033432298161 : Int) * 1565087686611913347569921368137354025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E0LogArgument / pow2z q11EdgeS000G037082E0LogK) = N3.frac (9053911351103465932870747828862033432298161) (12520701492895306780559370945098832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12520701492895306780559370945098832200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795073727542 : Int)-1) * 12520701492895306780559370945098832200000000 < (9053911351103465932870747828862033432298161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6940191162007119548651670971405673481319935 rfl
  have hInt18 : (9053911351103465932870747828862033432298161 : Int) * 1099511627776 ≤ (795073727542 : Int) * 12520701492895306780559370945098832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5580510330888187231907699973693158718680064 rfl
  have hBridge19 : (rup (q11EdgeS000G037082E0LogArgument / pow2z q11EdgeS000G037082E0LogK)) = N3.frac (795073727542) 1099511627776 := root129_rup_cert (795073727542 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082E0LogUp = N3.frac (397536863771) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795073727542 : Int) * 549755813888 = (397536863771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082E0LogArgument / pow2z q11EdgeS000G037082E0LogK)) = q11EdgeS000G037082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082E0LogY_exact : logCoordinate q11EdgeS000G037082E0LogDown = q11EdgeS000G037082E0LogY := by
  have hBridge1 : q11EdgeS000G037082E0LogDown = N3.frac (795073727541) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795073727541 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304437900235 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082E0LogDown - (1 : Rat)) = N3.frac (-304437900235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795073727541 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894585355317 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082E0LogDown + (1 : Rat)) = N3.frac (1894585355317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304437900235 : Int) * 1099511627776 * (1894585355317 : Int) = (-304437900235 : Int) * 1099511627776 * (1894585355317 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082E0LogDown - (1 : Rat)) / (q11EdgeS000G037082E0LogDown + (1 : Rat))) = N3.frac (-304437900235) (1894585355317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082E0LogDown = ((q11EdgeS000G037082E0LogDown - (1 : Rat)) / (q11EdgeS000G037082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082E0LogDown = N3.frac (-304437900235) (1894585355317) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt23 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304437900235 : Int) * 1894585355317 = (-304437900235 : Int) * 1894585355317 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082E0LogDown = q11EdgeS000G037082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082E0LogH0 : Rat := ((59505538667868459243955737895794076619631024008039268950216274566201739631232253506670064321866066398301152843663689551119876 : Rat) / 58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451)
def q11EdgeS000G037082E0LogH1 : Rat := ((5564533196207072587327816978657097438365256737847198476015678265865137925570146742613493426325376673 : Rat) / 16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459)
def q11EdgeS000G037082E0LogH2 : Rat := ((4664642923173764842861824663681361119345556257900263782174179151526030685856 : Rat) / 22892343552830276994110374835629122195434179090293326189420522316303376883655)
def q11EdgeS000G037082E0LogH3 : Rat := ((1301691064992848006177917472209490392399001714489279 : Rat) / 8928735103753691986157919801113080942431650643890853)
def q11EdgeS000G037082E0LogH4 : Rat := ((40318132270293536859372404 : Rat) / 355355913189582670876878411)
def q11EdgeS000G037082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082E0LogP1 : Rat := ((92682435099495813055225 : Rat) / 3589453668581643140170489)
def q11EdgeS000G037082E0LogP2 : Rat := ((8590033775972253462425501761270281548899800625 : Rat) / 12884177638894216430242308515314691114619986499121)
def q11EdgeS000G037082E0LogP3 : Rat := ((796145247944025338046980348295476334220572003152358092260274614515625 : Rat) / 46247158692586418169919949162887115546331674929885507453374792558188640169)
def q11EdgeS000G037082E0LogP4 : Rat := ((73788680272344130786136783896465787382762512175141437318650425172648476566442376164750390625 : Rat) / 166002033430581745712919899613144344994833570086403809878613915449524886111161078280680313733772641)
def q11EdgeS000G037082E0LogP5 : Rat := ((6838914570418981937186541950978450134475281888124676323093547749666206198489113979484172222871614156000293447265625 : Rat) / 595856607889414214522333667937283470379486862057360880014255517382359887081140562270335252592247421806788736965489903791449)
def q11EdgeS000G037082E0LogP6 : Rat := ((633847255823853581758527172870411592541580393555154993750693896627562886038265243430763129925108247822218913488765133336257191953369140625 : Rat) / 2138799687137271499192664106015238241475875494464185288784195937147301678144816599099758466215808915059276136157669669562842944340997709717360348561)
theorem q11EdgeS000G037082E0LogH6_exact : hsum (q11EdgeS000G037082E0LogY ^ 2) 6 0 = q11EdgeS000G037082E0LogH6 := by
  have hBridge1 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt2 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge6 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge8 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082E0LogH5_exact : hsum (q11EdgeS000G037082E0LogY ^ 2) 5 1 = q11EdgeS000G037082E0LogH5 := by
  have hBridge1 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt2 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge6 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge8 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92682435099495813055225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3589453668581643140170489 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH6)) = q11EdgeS000G037082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082E0LogY ^ 2) 5 0 q11EdgeS000G037082E0LogH6 q11EdgeS000G037082E0LogH5 q11EdgeS000G037082E0LogH6_exact hBridge32
theorem q11EdgeS000G037082E0LogH4_exact : hsum (q11EdgeS000G037082E0LogY ^ 2) 4 2 = q11EdgeS000G037082E0LogH4 := by
  have hBridge1 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt2 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge6 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge8 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E0LogH4 = N3.frac (40318132270293536859372404) (355355913189582670876878411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39483990354398074541875379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92682435099495813055225 : Int) * (1 : Int) * (39483990354398074541875379 : Int) = (92682435099495813055225 : Int) * 3589453668581643140170489 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH5) = N3.frac (92682435099495813055225) (39483990354398074541875379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39483990354398074541875379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355355913189582670876878411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39483990354398074541875379 + (92682435099495813055225 : Int) * 9) * (355355913189582670876878411 : Int) = (40318132270293536859372404 : Int) * 9 * 39483990354398074541875379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH5)) = N3.frac (40318132270293536859372404) (355355913189582670876878411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355355913189582670876878411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355355913189582670876878411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40318132270293536859372404 : Int) * 355355913189582670876878411 = (40318132270293536859372404 : Int) * 355355913189582670876878411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH5)) = q11EdgeS000G037082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082E0LogY ^ 2) 4 1 q11EdgeS000G037082E0LogH5 q11EdgeS000G037082E0LogH4 q11EdgeS000G037082E0LogH5_exact hBridge32
theorem q11EdgeS000G037082E0LogH3_exact : hsum (q11EdgeS000G037082E0LogY ^ 2) 3 3 = q11EdgeS000G037082E0LogH3 := by
  have hBridge1 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt2 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge6 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge8 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E0LogH3 = N3.frac (1301691064992848006177917472209490392399001714489279) (8928735103753691986157919801113080942431650643890853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082E0LogH4 = N3.frac (40318132270293536859372404) (355355913189582670876878411) := rfl
  have hInt19 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355355913189582670876878411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1275533586250527426593988543016154420347378663412979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92682435099495813055225 : Int) * (40318132270293536859372404 : Int) * (1275533586250527426593988543016154420347378663412979 : Int) = (3736782677474368511989847027619424578803293010900 : Int) * 3589453668581643140170489 * 355355913189582670876878411 := rfl
  have hBridge23 : ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH4) = N3.frac (3736782677474368511989847027619424578803293010900) (1275533586250527426593988543016154420347378663412979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1275533586250527426593988543016154420347378663412979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8928735103753691986157919801113080942431650643890853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1275533586250527426593988543016154420347378663412979 + (3736782677474368511989847027619424578803293010900 : Int) * 7) * (8928735103753691986157919801113080942431650643890853 : Int) = (1301691064992848006177917472209490392399001714489279 : Int) * 7 * 1275533586250527426593988543016154420347378663412979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH4)) = N3.frac (1301691064992848006177917472209490392399001714489279) (8928735103753691986157919801113080942431650643890853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8928735103753691986157919801113080942431650643890853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8928735103753691986157919801113080942431650643890853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1301691064992848006177917472209490392399001714489279 : Int) * 8928735103753691986157919801113080942431650643890853 = (1301691064992848006177917472209490392399001714489279 : Int) * 8928735103753691986157919801113080942431650643890853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH4)) = q11EdgeS000G037082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082E0LogY ^ 2) 3 2 q11EdgeS000G037082E0LogH4 q11EdgeS000G037082E0LogH3 q11EdgeS000G037082E0LogH4_exact hBridge32
theorem q11EdgeS000G037082E0LogH2_exact : hsum (q11EdgeS000G037082E0LogY ^ 2) 2 4 = q11EdgeS000G037082E0LogH2 := by
  have hBridge1 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt2 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge6 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge8 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E0LogH2 = N3.frac (4664642923173764842861824663681361119345556257900263782174179151526030685856) (22892343552830276994110374835629122195434179090293326189420522316303376883655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082E0LogH3 = N3.frac (1301691064992848006177917472209490392399001714489279) (8928735103753691986157919801113080942431650643890853) := rfl
  have hInt19 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8928735103753691986157919801113080942431650643890853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4578468710566055398822074967125824439086835818058665237884104463260675376731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92682435099495813055225 : Int) * (1301691064992848006177917472209490392399001714489279 : Int) * (4578468710566055398822074967125824439086835818058665237884104463260675376731 : Int) = (17234842521541888807949939311107336051744087968319708858014937653071061825 : Int) * 3589453668581643140170489 * 8928735103753691986157919801113080942431650643890853 := rfl
  have hBridge23 : ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH3) = N3.frac (17234842521541888807949939311107336051744087968319708858014937653071061825) (4578468710566055398822074967125824439086835818058665237884104463260675376731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4578468710566055398822074967125824439086835818058665237884104463260675376731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22892343552830276994110374835629122195434179090293326189420522316303376883655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4578468710566055398822074967125824439086835818058665237884104463260675376731 + (17234842521541888807949939311107336051744087968319708858014937653071061825 : Int) * 5) * (22892343552830276994110374835629122195434179090293326189420522316303376883655 : Int) = (4664642923173764842861824663681361119345556257900263782174179151526030685856 : Int) * 5 * 4578468710566055398822074967125824439086835818058665237884104463260675376731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH3)) = N3.frac (4664642923173764842861824663681361119345556257900263782174179151526030685856) (22892343552830276994110374835629122195434179090293326189420522316303376883655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22892343552830276994110374835629122195434179090293326189420522316303376883655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22892343552830276994110374835629122195434179090293326189420522316303376883655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4664642923173764842861824663681361119345556257900263782174179151526030685856 : Int) * 22892343552830276994110374835629122195434179090293326189420522316303376883655 = (4664642923173764842861824663681361119345556257900263782174179151526030685856 : Int) * 22892343552830276994110374835629122195434179090293326189420522316303376883655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH3)) = q11EdgeS000G037082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082E0LogY ^ 2) 2 3 q11EdgeS000G037082E0LogH3 q11EdgeS000G037082E0LogH2 q11EdgeS000G037082E0LogH3_exact hBridge32
theorem q11EdgeS000G037082E0LogH1_exact : hsum (q11EdgeS000G037082E0LogY ^ 2) 1 5 = q11EdgeS000G037082E0LogH1 := by
  have hBridge1 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt2 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge6 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge8 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E0LogH1 = N3.frac (5564533196207072587327816978657097438365256737847198476015678265865137925570146742613493426325376673) (16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082E0LogH2 = N3.frac (4664642923173764842861824663681361119345556257900263782174179151526030685856) (22892343552830276994110374835629122195434179090293326189420522316303376883655) := rfl
  have hInt19 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22892343552830276994110374835629122195434179090293326189420522316303376883655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92682435099495813055225 : Int) * (4664642923173764842861824663681361119345556257900263782174179151526030685856 : Int) * (16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 : Int) = (86466092997874978801460291423334053535748924995872750021419056030816683901831159351043073110879520 : Int) * 3589453668581643140170489 * 22892343552830276994110374835629122195434179090293326189420522316303376883655 := rfl
  have hBridge23 : ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH2) = N3.frac (86466092997874978801460291423334053535748924995872750021419056030816683901831159351043073110879520) (16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 + (86466092997874978801460291423334053535748924995872750021419056030816683901831159351043073110879520 : Int) * 3) * (16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 : Int) = (5564533196207072587327816978657097438365256737847198476015678265865137925570146742613493426325376673 : Int) * 3 * 16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH2)) = N3.frac (5564533196207072587327816978657097438365256737847198476015678265865137925570146742613493426325376673) (16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5564533196207072587327816978657097438365256737847198476015678265865137925570146742613493426325376673 : Int) * 16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 = (5564533196207072587327816978657097438365256737847198476015678265865137925570146742613493426325376673 : Int) * 16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH2)) = q11EdgeS000G037082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082E0LogY ^ 2) 1 4 q11EdgeS000G037082E0LogH2 q11EdgeS000G037082E0LogH1 q11EdgeS000G037082E0LogH2_exact hBridge32
theorem q11EdgeS000G037082E0LogH0_exact : hsum (q11EdgeS000G037082E0LogY ^ 2) 0 6 = q11EdgeS000G037082E0LogH0 := by
  have hBridge1 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt2 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge6 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge8 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082E0LogH0 = N3.frac (59505538667868459243955737895794076619631024008039268950216274566201739631232253506670064321866066398301152843663689551119876) (58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082E0LogH1 = N3.frac (5564533196207072587327816978657097438365256737847198476015678265865137925570146742613493426325376673) (16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459) := rfl
  have hInt19 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92682435099495813055225 : Int) * (5564533196207072587327816978657097438365256737847198476015678265865137925570146742613493426325376673 : Int) * (58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 : Int) = (515734486816452006244704770003013052061824664360541828804978345348110810199337841906874315233571639429067884080189075766425 : Int) * 3589453668581643140170489 * 16434201309627592825579070061701290154488523438553977177982777629502963725004946749787351059643491459 := rfl
  have hBridge23 : ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH1) = N3.frac (515734486816452006244704770003013052061824664360541828804978345348110810199337841906874315233571639429067884080189075766425) (58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 + (515734486816452006244704770003013052061824664360541828804978345348110810199337841906874315233571639429067884080189075766425 : Int) * 1) * (58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 : Int) = (59505538667868459243955737895794076619631024008039268950216274566201739631232253506670064321866066398301152843663689551119876 : Int) * 1 * 58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH1)) = N3.frac (59505538667868459243955737895794076619631024008039268950216274566201739631232253506670064321866066398301152843663689551119876) (58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59505538667868459243955737895794076619631024008039268950216274566201739631232253506670064321866066398301152843663689551119876 : Int) * 58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 = (59505538667868459243955737895794076619631024008039268950216274566201739631232253506670064321866066398301152843663689551119876 : Int) * 58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082E0LogY ^ 2) * q11EdgeS000G037082E0LogH1)) = q11EdgeS000G037082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082E0LogY ^ 2) 0 5 q11EdgeS000G037082E0LogH1 q11EdgeS000G037082E0LogH0 q11EdgeS000G037082E0LogH1_exact hBridge32
theorem q11EdgeS000G037082E0LogP0_exact : (q11EdgeS000G037082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082E0LogP0 := by
  have hBridge1 : q11EdgeS000G037082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082E0LogP1_exact : (q11EdgeS000G037082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082E0LogP1 := by
  have hBridge1 : q11EdgeS000G037082E0LogP1 = N3.frac (92682435099495813055225) (3589453668581643140170489) := rfl
  have hBridge2 : q11EdgeS000G037082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt4 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge8 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge10 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92682435099495813055225 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1 * 3589453668581643140170489 := rfl
  have hBridge15 : (q11EdgeS000G037082E0LogP0 * (q11EdgeS000G037082E0LogY ^ 2)) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92682435099495813055225 : Int) * 3589453668581643140170489 = (92682435099495813055225 : Int) * 3589453668581643140170489 := rfl
  have hBridge19 : (q11EdgeS000G037082E0LogP0 * (q11EdgeS000G037082E0LogY ^ 2)) = q11EdgeS000G037082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E0LogY ^ 2) 0 q11EdgeS000G037082E0LogP0 q11EdgeS000G037082E0LogP1 q11EdgeS000G037082E0LogP0_exact hBridge19
theorem q11EdgeS000G037082E0LogP2_exact : (q11EdgeS000G037082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082E0LogP2 := by
  have hBridge1 : q11EdgeS000G037082E0LogP2 = N3.frac (8590033775972253462425501761270281548899800625) (12884177638894216430242308515314691114619986499121) := rfl
  have hBridge2 : q11EdgeS000G037082E0LogP1 = N3.frac (92682435099495813055225) (3589453668581643140170489) := rfl
  have hBridge3 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt4 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge8 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge10 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge9.trans hBridge8
  have hInt11 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12884177638894216430242308515314691114619986499121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92682435099495813055225 : Int) * (92682435099495813055225 : Int) * (12884177638894216430242308515314691114619986499121 : Int) = (8590033775972253462425501761270281548899800625 : Int) * 3589453668581643140170489 * 3589453668581643140170489 := rfl
  have hBridge15 : (q11EdgeS000G037082E0LogP1 * (q11EdgeS000G037082E0LogY ^ 2)) = N3.frac (8590033775972253462425501761270281548899800625) (12884177638894216430242308515314691114619986499121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12884177638894216430242308515314691114619986499121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12884177638894216430242308515314691114619986499121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8590033775972253462425501761270281548899800625 : Int) * 12884177638894216430242308515314691114619986499121 = (8590033775972253462425501761270281548899800625 : Int) * 12884177638894216430242308515314691114619986499121 := rfl
  have hBridge19 : (q11EdgeS000G037082E0LogP1 * (q11EdgeS000G037082E0LogY ^ 2)) = q11EdgeS000G037082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E0LogY ^ 2) 1 q11EdgeS000G037082E0LogP1 q11EdgeS000G037082E0LogP2 q11EdgeS000G037082E0LogP1_exact hBridge19
theorem q11EdgeS000G037082E0LogP3_exact : (q11EdgeS000G037082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082E0LogP3 := by
  have hBridge1 : q11EdgeS000G037082E0LogP3 = N3.frac (796145247944025338046980348295476334220572003152358092260274614515625) (46247158692586418169919949162887115546331674929885507453374792558188640169) := rfl
  have hBridge2 : q11EdgeS000G037082E0LogP2 = N3.frac (8590033775972253462425501761270281548899800625) (12884177638894216430242308515314691114619986499121) := rfl
  have hBridge3 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt4 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge8 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge10 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge9.trans hBridge8
  have hInt11 : (12884177638894216430242308515314691114619986499121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46247158692586418169919949162887115546331674929885507453374792558188640169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8590033775972253462425501761270281548899800625 : Int) * (92682435099495813055225 : Int) * (46247158692586418169919949162887115546331674929885507453374792558188640169 : Int) = (796145247944025338046980348295476334220572003152358092260274614515625 : Int) * 12884177638894216430242308515314691114619986499121 * 3589453668581643140170489 := rfl
  have hBridge15 : (q11EdgeS000G037082E0LogP2 * (q11EdgeS000G037082E0LogY ^ 2)) = N3.frac (796145247944025338046980348295476334220572003152358092260274614515625) (46247158692586418169919949162887115546331674929885507453374792558188640169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46247158692586418169919949162887115546331674929885507453374792558188640169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46247158692586418169919949162887115546331674929885507453374792558188640169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (796145247944025338046980348295476334220572003152358092260274614515625 : Int) * 46247158692586418169919949162887115546331674929885507453374792558188640169 = (796145247944025338046980348295476334220572003152358092260274614515625 : Int) * 46247158692586418169919949162887115546331674929885507453374792558188640169 := rfl
  have hBridge19 : (q11EdgeS000G037082E0LogP2 * (q11EdgeS000G037082E0LogY ^ 2)) = q11EdgeS000G037082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E0LogY ^ 2) 2 q11EdgeS000G037082E0LogP2 q11EdgeS000G037082E0LogP3 q11EdgeS000G037082E0LogP2_exact hBridge19
theorem q11EdgeS000G037082E0LogP4_exact : (q11EdgeS000G037082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082E0LogP4 := by
  have hBridge1 : q11EdgeS000G037082E0LogP4 = N3.frac (73788680272344130786136783896465787382762512175141437318650425172648476566442376164750390625) (166002033430581745712919899613144344994833570086403809878613915449524886111161078280680313733772641) := rfl
  have hBridge2 : q11EdgeS000G037082E0LogP3 = N3.frac (796145247944025338046980348295476334220572003152358092260274614515625) (46247158692586418169919949162887115546331674929885507453374792558188640169) := rfl
  have hBridge3 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt4 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge8 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge10 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge9.trans hBridge8
  have hInt11 : (46247158692586418169919949162887115546331674929885507453374792558188640169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166002033430581745712919899613144344994833570086403809878613915449524886111161078280680313733772641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (796145247944025338046980348295476334220572003152358092260274614515625 : Int) * (92682435099495813055225 : Int) * (166002033430581745712919899613144344994833570086403809878613915449524886111161078280680313733772641 : Int) = (73788680272344130786136783896465787382762512175141437318650425172648476566442376164750390625 : Int) * 46247158692586418169919949162887115546331674929885507453374792558188640169 * 3589453668581643140170489 := rfl
  have hBridge15 : (q11EdgeS000G037082E0LogP3 * (q11EdgeS000G037082E0LogY ^ 2)) = N3.frac (73788680272344130786136783896465787382762512175141437318650425172648476566442376164750390625) (166002033430581745712919899613144344994833570086403809878613915449524886111161078280680313733772641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166002033430581745712919899613144344994833570086403809878613915449524886111161078280680313733772641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166002033430581745712919899613144344994833570086403809878613915449524886111161078280680313733772641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73788680272344130786136783896465787382762512175141437318650425172648476566442376164750390625 : Int) * 166002033430581745712919899613144344994833570086403809878613915449524886111161078280680313733772641 = (73788680272344130786136783896465787382762512175141437318650425172648476566442376164750390625 : Int) * 166002033430581745712919899613144344994833570086403809878613915449524886111161078280680313733772641 := rfl
  have hBridge19 : (q11EdgeS000G037082E0LogP3 * (q11EdgeS000G037082E0LogY ^ 2)) = q11EdgeS000G037082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E0LogY ^ 2) 3 q11EdgeS000G037082E0LogP3 q11EdgeS000G037082E0LogP4 q11EdgeS000G037082E0LogP3_exact hBridge19
theorem q11EdgeS000G037082E0LogP5_exact : (q11EdgeS000G037082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082E0LogP5 := by
  have hBridge1 : q11EdgeS000G037082E0LogP5 = N3.frac (6838914570418981937186541950978450134475281888124676323093547749666206198489113979484172222871614156000293447265625) (595856607889414214522333667937283470379486862057360880014255517382359887081140562270335252592247421806788736965489903791449) := rfl
  have hBridge2 : q11EdgeS000G037082E0LogP4 = N3.frac (73788680272344130786136783896465787382762512175141437318650425172648476566442376164750390625) (166002033430581745712919899613144344994833570086403809878613915449524886111161078280680313733772641) := rfl
  have hBridge3 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt4 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge8 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge10 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge9.trans hBridge8
  have hInt11 : (166002033430581745712919899613144344994833570086403809878613915449524886111161078280680313733772641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595856607889414214522333667937283470379486862057360880014255517382359887081140562270335252592247421806788736965489903791449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73788680272344130786136783896465787382762512175141437318650425172648476566442376164750390625 : Int) * (92682435099495813055225 : Int) * (595856607889414214522333667937283470379486862057360880014255517382359887081140562270335252592247421806788736965489903791449 : Int) = (6838914570418981937186541950978450134475281888124676323093547749666206198489113979484172222871614156000293447265625 : Int) * 166002033430581745712919899613144344994833570086403809878613915449524886111161078280680313733772641 * 3589453668581643140170489 := rfl
  have hBridge15 : (q11EdgeS000G037082E0LogP4 * (q11EdgeS000G037082E0LogY ^ 2)) = N3.frac (6838914570418981937186541950978450134475281888124676323093547749666206198489113979484172222871614156000293447265625) (595856607889414214522333667937283470379486862057360880014255517382359887081140562270335252592247421806788736965489903791449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595856607889414214522333667937283470379486862057360880014255517382359887081140562270335252592247421806788736965489903791449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595856607889414214522333667937283470379486862057360880014255517382359887081140562270335252592247421806788736965489903791449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6838914570418981937186541950978450134475281888124676323093547749666206198489113979484172222871614156000293447265625 : Int) * 595856607889414214522333667937283470379486862057360880014255517382359887081140562270335252592247421806788736965489903791449 = (6838914570418981937186541950978450134475281888124676323093547749666206198489113979484172222871614156000293447265625 : Int) * 595856607889414214522333667937283470379486862057360880014255517382359887081140562270335252592247421806788736965489903791449 := rfl
  have hBridge19 : (q11EdgeS000G037082E0LogP4 * (q11EdgeS000G037082E0LogY ^ 2)) = q11EdgeS000G037082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E0LogY ^ 2) 4 q11EdgeS000G037082E0LogP4 q11EdgeS000G037082E0LogP5 q11EdgeS000G037082E0LogP4_exact hBridge19
theorem q11EdgeS000G037082E0LogP6_exact : (q11EdgeS000G037082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082E0LogP6 := by
  have hBridge1 : q11EdgeS000G037082E0LogP6 = N3.frac (633847255823853581758527172870411592541580393555154993750693896627562886038265243430763129925108247822218913488765133336257191953369140625) (2138799687137271499192664106015238241475875494464185288784195937147301678144816599099758466215808915059276136157669669562842944340997709717360348561) := rfl
  have hBridge2 : q11EdgeS000G037082E0LogP5 = N3.frac (6838914570418981937186541950978450134475281888124676323093547749666206198489113979484172222871614156000293447265625) (595856607889414214522333667937283470379486862057360880014255517382359887081140562270335252592247421806788736965489903791449) := rfl
  have hBridge3 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hInt4 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge8 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge10 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge9.trans hBridge8
  have hInt11 : (595856607889414214522333667937283470379486862057360880014255517382359887081140562270335252592247421806788736965489903791449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2138799687137271499192664106015238241475875494464185288784195937147301678144816599099758466215808915059276136157669669562842944340997709717360348561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6838914570418981937186541950978450134475281888124676323093547749666206198489113979484172222871614156000293447265625 : Int) * (92682435099495813055225 : Int) * (2138799687137271499192664106015238241475875494464185288784195937147301678144816599099758466215808915059276136157669669562842944340997709717360348561 : Int) = (633847255823853581758527172870411592541580393555154993750693896627562886038265243430763129925108247822218913488765133336257191953369140625 : Int) * 595856607889414214522333667937283470379486862057360880014255517382359887081140562270335252592247421806788736965489903791449 * 3589453668581643140170489 := rfl
  have hBridge15 : (q11EdgeS000G037082E0LogP5 * (q11EdgeS000G037082E0LogY ^ 2)) = N3.frac (633847255823853581758527172870411592541580393555154993750693896627562886038265243430763129925108247822218913488765133336257191953369140625) (2138799687137271499192664106015238241475875494464185288784195937147301678144816599099758466215808915059276136157669669562842944340997709717360348561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2138799687137271499192664106015238241475875494464185288784195937147301678144816599099758466215808915059276136157669669562842944340997709717360348561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2138799687137271499192664106015238241475875494464185288784195937147301678144816599099758466215808915059276136157669669562842944340997709717360348561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (633847255823853581758527172870411592541580393555154993750693896627562886038265243430763129925108247822218913488765133336257191953369140625 : Int) * 2138799687137271499192664106015238241475875494464185288784195937147301678144816599099758466215808915059276136157669669562842944340997709717360348561 = (633847255823853581758527172870411592541580393555154993750693896627562886038265243430763129925108247822218913488765133336257191953369140625 : Int) * 2138799687137271499192664106015238241475875494464185288784195937147301678144816599099758466215808915059276136157669669562842944340997709717360348561 := rfl
  have hBridge19 : (q11EdgeS000G037082E0LogP5 * (q11EdgeS000G037082E0LogY ^ 2)) = q11EdgeS000G037082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E0LogY ^ 2) 5 q11EdgeS000G037082E0LogP5 q11EdgeS000G037082E0LogP6 q11EdgeS000G037082E0LogP5_exact hBridge19
def q11EdgeS000G037082E0LogPositive : QI := ⟨((482480822075 : Rat) / 274877906944), ((964961644259 : Rat) / 549755813888)⟩
theorem q11EdgeS000G037082E0LogPositive_exact : logPos q11EdgeS000G037082E0LogArgument q11EdgeS000G037082E0LogK = q11EdgeS000G037082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082E0LogArgument q11EdgeS000G037082E0LogK q11EdgeS000G037082E0LogDown q11EdgeS000G037082E0LogUp q11EdgeS000G037082E0LogY q11EdgeS000G037082E0LogH0 q11EdgeS000G037082E0LogP6 q11EdgeS000G037082E0LogPositive
    q11EdgeS000G037082E0LogDown_exact q11EdgeS000G037082E0LogUp_exact q11EdgeS000G037082E0LogY_exact q11EdgeS000G037082E0LogH0_exact q11EdgeS000G037082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E0LogDown = N3.frac (795073727541) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082E0LogUp = N3.frac (397536863771) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G037082E0LogY = N3.frac (-304437900235) (1894585355317) := rfl
  have hBridge7 : q11EdgeS000G037082E0LogH0 = N3.frac (59505538667868459243955737895794076619631024008039268950216274566201739631232253506670064321866066398301152843663689551119876) (58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451) := rfl
  have hBridge8 : q11EdgeS000G037082E0LogP6 = N3.frac (633847255823853581758527172870411592541580393555154993750693896627562886038265243430763129925108247822218913488765133336257191953369140625) (2138799687137271499192664106015238241475875494464185288784195937147301678144816599099758466215808915059276136157669669562842944340997709717360348561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795073727541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795073727540 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894585355317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894585355316 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304437900235 : Int) * 1 < (0 : Int) * 1894585355317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304437900234 rfl
  have hBridge16 : q11EdgeS000G037082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G037082E0LogY) = N3.frac (304437900235) (1894585355317) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304437900235) (1894585355317))
  have hInt18 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304437900235 : Int) * (59505538667868459243955737895794076619631024008039268950216274566201739631232253506670064321866066398301152843663689551119876 : Int) * (111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967 : Int) = (-18115741244398472795414560460275565924031175729470348798628275378058693112736530483177849949081294451197892142904772871455844742213570860 : Int) * 1894585355317 * 58989804181052007237711033125791063567569199343678727121411296220853628821032915664763190006632494758872084959583500475353451 := rfl
  have hBridge22 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogH0) = N3.frac (-18115741244398472795414560460275565924031175729470348798628275378058693112736530483177849949081294451197892142904772871455844742213570860) (111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18115741244398472795414560460275565924031175729470348798628275378058693112736530483177849949081294451197892142904772871455844742213570860 : Int) * (111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967 : Int) = (-36231482488796945590829120920551131848062351458940697597256550756117386225473060966355699898162588902395784285809545742911689484427141720 : Int) * 1 * 111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogH0)) = N3.frac (-36231482488796945590829120920551131848062351458940697597256550756117386225473060966355699898162588902395784285809545742911689484427141720) (111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2138799687137271499192664106015238241475875494464185288784195937147301678144816599099758466215808915059276136157669669562842944340997709717360348561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4052138565206855957851830803934712300742977820163081551882130114514368349255787729787215436044357273740154950539097462043432779764955600275148379621769154648837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304437900235 : Int) * (633847255823853581758527172870411592541580393555154993750693896627562886038265243430763129925108247822218913488765133336257191953369140625 : Int) * (4052138565206855957851830803934712300742977820163081551882130114514368349255787729787215436044357273740154950539097462043432779764955600275148379621769154648837 : Int) = (192967127632730859456649911314858962993561121942376312957435796963525392850906068572042654878056447772076337601022775455969939712201039205721435546875 : Int) * 1894585355317 * 2138799687137271499192664106015238241475875494464185288784195937147301678144816599099758466215808915059276136157669669562842944340997709717360348561 := rfl
  have hBridge32 : ((-q11EdgeS000G037082E0LogY) * q11EdgeS000G037082E0LogP6) = N3.frac (192967127632730859456649911314858962993561121942376312957435796963525392850906068572042654878056447772076337601022775455969939712201039205721435546875) (4052138565206855957851830803934712300742977820163081551882130114514368349255787729787215436044357273740154950539097462043432779764955600275148379621769154648837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894585355317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304437900235 : Int) * (-304437900235 : Int) * (3589453668581643140170489 : Int) = (92682435099495813055225 : Int) * 1894585355317 * 1894585355317 := rfl
  have hBridge37 : (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) = N3.frac (92682435099495813055225) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G037082E0LogY ^ 2) = (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogY) := pow_two q11EdgeS000G037082E0LogY
  have hBridge39 : (q11EdgeS000G037082E0LogY ^ 2) = N3.frac (92682435099495813055225) (3589453668581643140170489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3589453668581643140170489 - (92682435099495813055225 : Int) * 1) * (3589453668581643140170489 : Int) = (3496771233482147327115264 : Int) * 1 * 3589453668581643140170489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G037082E0LogY ^ 2)) = N3.frac (3496771233482147327115264) (3589453668581643140170489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4052138565206855957851830803934712300742977820163081551882130114514368349255787729787215436044357273740154950539097462043432779764955600275148379621769154648837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3589453668581643140170489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3947509252709739867997080223887769379632389786999098084672910053411022544742714120150566110870616762562507194285640778978848199119063535495934643799996248358912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3496771233482147327115264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (192967127632730859456649911314858962993561121942376312957435796963525392850906068572042654878056447772076337601022775455969939712201039205721435546875 : Int) * 3589453668581643140170489 * (3947509252709739867997080223887769379632389786999098084672910053411022544742714120150566110870616762562507194285640778978848199119063535495934643799996248358912 : Int) = (192967127632730859456649911314858962993561121942376312957435796963525392850906068572042654878056447772076337601022775455969939712201039205721435546875 : Int) * 4052138565206855957851830803934712300742977820163081551882130114514368349255787729787215436044357273740154950539097462043432779764955600275148379621769154648837 * (3496771233482147327115264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G037082E0LogY) * q11EdgeS000G037082E0LogP6) / ((1 : Rat) - (q11EdgeS000G037082E0LogY ^ 2))) = N3.frac (192967127632730859456649911314858962993561121942376312957435796963525392850906068572042654878056447772076337601022775455969939712201039205721435546875) (3947509252709739867997080223887769379632389786999098084672910053411022544742714120150566110870616762562507194285640778978848199119063535495934643799996248358912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3947509252709739867997080223887769379632389786999098084672910053411022544742714120150566110870616762562507194285640778978848199119063535495934643799996248358912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1973754626354869933998540111943884689816194893499549042336455026705511272371357060075283055435308381281253597142820389489424099559531767747967321899998124179456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (192967127632730859456649911314858962993561121942376312957435796963525392850906068572042654878056447772076337601022775455969939712201039205721435546875 : Int) * (1973754626354869933998540111943884689816194893499549042336455026705511272371357060075283055435308381281253597142820389489424099559531767747967321899998124179456 : Int) = (192967127632730859456649911314858962993561121942376312957435796963525392850906068572042654878056447772076337601022775455969939712201039205721435546875 : Int) * 1 * 3947509252709739867997080223887769379632389786999098084672910053411022544742714120150566110870616762562507194285640778978848199119063535495934643799996248358912 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G037082E0LogY) * q11EdgeS000G037082E0LogP6) / ((1 : Rat) - (q11EdgeS000G037082E0LogY ^ 2)))) = N3.frac (192967127632730859456649911314858962993561121942376312957435796963525392850906068572042654878056447772076337601022775455969939712201039205721435546875) (1973754626354869933998540111943884689816194893499549042336455026705511272371357060075283055435308381281253597142820389489424099559531767747967321899998124179456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G037082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G037082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G037082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G037082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397536863771 : Int) * 1099511627776 - (795073727541 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G037082E0LogUp - q11EdgeS000G037082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795073727541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795073727541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795073727541 : Int) = (1 : Int) * 1099511627776 * (795073727541 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G037082E0LogUp - q11EdgeS000G037082E0LogDown) / q11EdgeS000G037082E0LogDown) = N3.frac (1) (795073727541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1973754626354869933998540111943884689816194893499549042336455026705511272371357060075283055435308381281253597142820389489424099559531767747967321899998124179456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-36231482488796945590829120920551131848062351458940697597256550756117386225473060966355699898162588902395784285809545742911689484427141720 : Int) * 1973754626354869933998540111943884689816194893499549042336455026705511272371357060075283055435308381281253597142820389489424099559531767747967321899998124179456 - (192967127632730859456649911314858962993561121942376312957435796963525392850906068572042654878056447772076337601022775455969939712201039205721435546875 : Int) * 111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967) * (65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048 : Int) = (-21115534291907467971825851531008291049070244570973125450371217141160645295219114153546460648011630105482847962285864742055190529967355079401245667669006123582555 : Int) * 111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967 * 1973754626354869933998540111943884689816194893499549042336455026705511272371357060075283055435308381281253597142820389489424099559531767747967321899998124179456 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082E0LogY) * q11EdgeS000G037082E0LogP6) / ((1 : Rat) - (q11EdgeS000G037082E0LogY ^ 2))))) = N3.frac (-21115534291907467971825851531008291049070244570973125450371217141160645295219114153546460648011630105482847962285864742055190529967355079401245667669006123582555) (65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G037082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (31058265051703790579772865149568650609938827269308623503257282200470863336684600344888849653894985476628002503258263041091439860088609855500660716390580224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-21115534291907467971825851531008291049070244570973125450371217141160645295219114153546460648011630105482847962285864742055190529967355079401245667669006123582555 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048) * (31058265051703790579772865149568650609938827269308623503257282200470863336684600344888849653894985476628002503258263041091439860088609855500660716390580224000000000000000000000 : Int) = (54515175195322107080329641567746357082809083349351058162547523707056412543451786962073086935501342229994186733046095346859746523909700442685389568501391364450916767424127023849 : Int) * 65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082E0LogY) * q11EdgeS000G037082E0LogP6) / ((1 : Rat) - (q11EdgeS000G037082E0LogY ^ 2))))) + ((q11EdgeS000G037082E0LogK : Rat) * L2.lo)) = N3.frac (54515175195322107080329641567746357082809083349351058162547523707056412543451786962073086935501342229994186733046095346859746523909700442685389568501391364450916767424127023849) (31058265051703790579772865149568650609938827269308623503257282200470863336684600344888849653894985476628002503258263041091439860088609855500660716390580224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1973754626354869933998540111943884689816194893499549042336455026705511272371357060075283055435308381281253597142820389489424099559531767747967321899998124179456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-36231482488796945590829120920551131848062351458940697597256550756117386225473060966355699898162588902395784285809545742911689484427141720 : Int) * 1973754626354869933998540111943884689816194893499549042336455026705511272371357060075283055435308381281253597142820389489424099559531767747967321899998124179456 + (192967127632730859456649911314858962993561121942376312957435796963525392850906068572042654878056447772076337601022775455969939712201039205721435546875 : Int) * 111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967) * (65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048 : Int) = (-21115534279171637548065614806869396902289553013398091402174380485969882695626438225386660122256814883531122409328826460387687349873339058395977080091391377488805 : Int) * 111761219114438669331314813376398019325866425176528764421213305249083511664945478327677863595378208669375809321305117832428156363997148967 * 1973754626354869933998540111943884689816194893499549042336455026705511272371357060075283055435308381281253597142820389489424099559531767747967321899998124179456 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082E0LogY) * q11EdgeS000G037082E0LogP6) / ((1 : Rat) - (q11EdgeS000G037082E0LogY ^ 2))))) = N3.frac (-21115534279171637548065614806869396902289553013398091402174380485969882695626438225386660122256814883531122409328826460387687349873339058395977080091391377488805) (65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795073727541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-21115534279171637548065614806869396902289553013398091402174380485969882695626438225386660122256814883531122409328826460387687349873339058395977080091391377488805 : Int) * 795073727541 + (1 : Int) * 65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048) * (65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048 : Int) = (-21115534279089715708098450362508734662352362983525660935956119652691179845120218907358069131060577538120511485299210199648523627270210680394408307543038492883877 : Int) * 65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048 * 795073727541 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082E0LogY) * q11EdgeS000G037082E0LogP6) / ((1 : Rat) - (q11EdgeS000G037082E0LogY ^ 2))))) + ((q11EdgeS000G037082E0LogUp - q11EdgeS000G037082E0LogDown) / q11EdgeS000G037082E0LogDown)) = N3.frac (-21115534279089715708098450362508734662352362983525660935956119652691179845120218907358069131060577538120511485299210199648523627270210680394408307543038492883877) (65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G037082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (31058265051703790579772865149568650609938827269308623503257282200470863336684600344888849653894985476628002503258263041091439860088609855500660716390580224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-21115534279089715708098450362508734662352362983525660935956119652691179845120218907358069131060577538120511485299210199648523627270210680394408307543038492883877 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048) * (31058265051703790579772865149568650609938827269308623503257282200470863336684600344888849653894985476628002503258263041091439860088609855500660716390580224000000000000000000000 : Int) = (54515175201434087644410262751384304408603177939790811265187151537049622766311267006358020565927661789239195916679303656106530261480598316357059693500609959815357096436091733271 : Int) * 65133902669710707821951823694148194763934431485485118397103015881281871988254782982484340829365176582281368705713072853150995285464548335682921622699938097922048 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082E0LogY) * q11EdgeS000G037082E0LogP6) / ((1 : Rat) - (q11EdgeS000G037082E0LogY ^ 2))))) + ((q11EdgeS000G037082E0LogUp - q11EdgeS000G037082E0LogDown) / q11EdgeS000G037082E0LogDown)) + ((q11EdgeS000G037082E0LogK : Rat) * L2.hi)) = N3.frac (54515175201434087644410262751384304408603177939790811265187151537049622766311267006358020565927661789239195916679303656106530261480598316357059693500609959815357096436091733271) (31058265051703790579772865149568650609938827269308623503257282200470863336684600344888849653894985476628002503258263041091439860088609855500660716390580224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (31058265051703790579772865149568650609938827269308623503257282200470863336684600344888849653894985476628002503258263041091439860088609855500660716390580224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929923288300 : Int) * 31058265051703790579772865149568650609938827269308623503257282200470863336684600344888849653894985476628002503258263041091439860088609855500660716390580224000000000000000000000 ≤ (54515175195322107080329641567746357082809083349351058162547523707056412543451786962073086935501342229994186733046095346859746523909700442685389568501391364450916767424127023849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25279663241607614247428144286619874653631694617719564849757554035404694865750969884913043999100638919997393257109594710810575669937504516512783001226576205993914568004362829824 rfl
  have hInt115 : (54515175195322107080329641567746357082809083349351058162547523707056412543451786962073086935501342229994186733046095346859746523909700442685389568501391364450916767424127023849 : Int) * 1099511627776 < ((1929923288300 : Int)+1) * 31058265051703790579772865149568650609938827269308623503257282200470863336684600344888849653894985476628002503258263041091439860088609855500660716390580224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5778601810096176332344720862948775956307132651589058653499728165066168470933630459975805654794346556630609246148668330280864190151105338987877715164004018006085431995637170175 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082E0LogY) * q11EdgeS000G037082E0LogP6) / ((1 : Rat) - (q11EdgeS000G037082E0LogY ^ 2))))) + ((q11EdgeS000G037082E0LogK : Rat) * L2.lo))) = N3.frac (1929923288300) 1099511627776 := root129_rdn_cert (1929923288300 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (31058265051703790579772865149568650609938827269308623503257282200470863336684600344888849653894985476628002503258263041091439860088609855500660716390580224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929923288518 : Int)-1) * 31058265051703790579772865149568650609938827269308623503257282200470863336684600344888849653894985476628002503258263041091439860088609855500660716390580224000000000000000000000 < (54515175201434087644410262751384304408603177939790811265187151537049622766311267006358020565927661789239195916679303656106530261480598316357059693500609959815357096436091733271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5829845969443532955703688457433827239435158720591862321592483697217979609908636986200488522115707592338615879286494583191255317304398787269636061674741697160230004454426935295 rfl
  have hInt119 : (54515175201434087644410262751384304408603177939790811265187151537049622766311267006358020565927661789239195916679303656106530261480598316357059693500609959815357096436091733271 : Int) * 1099511627776 ≤ (1929923288518 : Int) * 31058265051703790579772865149568650609938827269308623503257282200470863336684600344888849653894985476628002503258263041091439860088609855500660716390580224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25228419082260257624069176692134823370503668548716761181664798503252883726775963358688361131779277884289386623971768457900184542784211068231024654715838526839769995545573064704 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082E0LogY) * q11EdgeS000G037082E0LogP6) / ((1 : Rat) - (q11EdgeS000G037082E0LogY ^ 2))))) + ((q11EdgeS000G037082E0LogUp - q11EdgeS000G037082E0LogDown) / q11EdgeS000G037082E0LogDown)) + ((q11EdgeS000G037082E0LogK : Rat) * L2.hi))) = N3.frac (1929923288518) 1099511627776 := root129_rup_cert (1929923288518 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G037082E0LogPositive.lo = N3.frac (482480822075) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G037082E0LogPositive.hi = N3.frac (964961644259) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929923288300 : Int) * 274877906944 = (482480822075 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082E0LogY) * q11EdgeS000G037082E0LogP6) / ((1 : Rat) - (q11EdgeS000G037082E0LogY ^ 2))))) + ((q11EdgeS000G037082E0LogK : Rat) * L2.lo))) = q11EdgeS000G037082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929923288518 : Int) * 549755813888 = (964961644259 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G037082E0LogY * q11EdgeS000G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082E0LogY) * q11EdgeS000G037082E0LogP6) / ((1 : Rat) - (q11EdgeS000G037082E0LogY ^ 2))))) + ((q11EdgeS000G037082E0LogUp - q11EdgeS000G037082E0LogDown) / q11EdgeS000G037082E0LogDown)) + ((q11EdgeS000G037082E0LogK : Rat) * L2.hi))) = q11EdgeS000G037082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G037082E0LogValue : QI := ⟨((482480822075 : Rat) / 274877906944), ((964961644259 : Rat) / 549755813888)⟩
theorem q11EdgeS000G037082E0LogValue_exact : logI q11EdgeS000G037082E0LogArgument = q11EdgeS000G037082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082E0LogArgument q11EdgeS000G037082E0LogK q11EdgeS000G037082E0LogPositive q11EdgeS000G037082E0LogValue q11EdgeS000G037082E0LogK_exact q11EdgeS000G037082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E0LogArgument = N3.frac (9053911351103465932870747828862033432298161) (1565087686611913347569921368137354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt7 : (0 : Int) * 1565087686611913347569921368137354025000000 < (9053911351103465932870747828862033432298161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9053911351103465932870747828862033432298160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082E0LogPositive.lo = N3.frac (482480822075) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G037082E0LogPositive.hi = N3.frac (964961644259) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G037082E0LogValue.lo = N3.frac (482480822075) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G037082E0LogValue.hi = N3.frac (964961644259) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (482480822075 : Int) * 274877906944 = (482480822075 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G037082E0LogPositive.lo = q11EdgeS000G037082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (964961644259 : Int) * 549755813888 = (964961644259 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G037082E0LogPositive.hi = q11EdgeS000G037082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082E0AtanMagnitude : Rat := ((3007844596103591981881 : Rat) / 82354336825000000000)
def q11EdgeS000G037082E0AtanReduced : Rat := ((82354336825000000000 : Rat) / 3007844596103591981881)
def q11EdgeS000G037082E0AtanRatio : Rat := ((82354336825000000000 : Rat) / 3007844596103591981881)
def q11EdgeS000G037082E0AtanDown : Rat := ((30104464523 : Rat) / 1099511627776)
def q11EdgeS000G037082E0AtanUp : Rat := ((7526116131 : Rat) / 274877906944)
def q11EdgeS000G037082E0AtanIndex : Nat := 0
theorem q11EdgeS000G037082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082E0AtanArgument = q11EdgeS000G037082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082E0AtanArgument = N3.frac (3007844596103591981881) (82354336825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (0 : Int) * 82354336825000000000 ≤ (3007844596103591981881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007844596103591981881 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082E0AtanMagnitude = N3.frac (3007844596103591981881) (82354336825000000000) := rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007844596103591981881 : Int) * 82354336825000000000 = (3007844596103591981881 : Int) * 82354336825000000000 := rfl
  have hBridge11 : q11EdgeS000G037082E0AtanArgument = q11EdgeS000G037082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082E0AtanMagnitude = q11EdgeS000G037082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G037082E0AtanMagnitude = N3.frac (3007844596103591981881) (82354336825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (1 : Int) * 82354336825000000000 < (3007844596103591981881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925490259278591981880 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007844596103591981881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007844596103591981881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82354336825000000000 * (3007844596103591981881 : Int) = (82354336825000000000 : Int) * 1 * (3007844596103591981881 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082E0AtanMagnitude) = N3.frac (82354336825000000000) (3007844596103591981881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082E0AtanReduced = N3.frac (82354336825000000000) (3007844596103591981881) := rfl
  have hInt14 : (3007844596103591981881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007844596103591981881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82354336825000000000 : Int) * 3007844596103591981881 = (82354336825000000000 : Int) * 3007844596103591981881 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082E0AtanMagnitude) = q11EdgeS000G037082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082E0AtanIndex_exact : atIdx q11EdgeS000G037082E0AtanReduced = q11EdgeS000G037082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G037082E0AtanReduced = N3.frac (82354336825000000000) (3007844596103591981881) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007844596103591981881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007844596103591981880 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (82354336825000000000 : Int) * 8 < (1 : Int) * 3007844596103591981881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2349009901503591981880 rfl
  have hBridge13 : q11EdgeS000G037082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082E0AtanIndex]
theorem q11EdgeS000G037082E0AtanRatio_exact : (q11EdgeS000G037082E0AtanReduced - (q11EdgeS000G037082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082E0AtanReduced * ((q11EdgeS000G037082E0AtanIndex : Rat) / 4)) = q11EdgeS000G037082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G037082E0AtanReduced = N3.frac (82354336825000000000) (3007844596103591981881) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007844596103591981881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007844596103591981881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82354336825000000000 : Int) * 1 - (0 : Int) * 3007844596103591981881) * (3007844596103591981881 : Int) = (82354336825000000000 : Int) * 3007844596103591981881 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082E0AtanReduced - ((q11EdgeS000G037082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (82354336825000000000) (3007844596103591981881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007844596103591981881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82354336825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007844596103591981881 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082E0AtanReduced * ((q11EdgeS000G037082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082E0AtanReduced * ((q11EdgeS000G037082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007844596103591981881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007844596103591981881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (82354336825000000000 : Int) * 1 * (3007844596103591981881 : Int) = (82354336825000000000 : Int) * 3007844596103591981881 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082E0AtanReduced - ((q11EdgeS000G037082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082E0AtanReduced * ((q11EdgeS000G037082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (82354336825000000000) (3007844596103591981881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082E0AtanRatio = N3.frac (82354336825000000000) (3007844596103591981881) := rfl
  have hInt35 : (3007844596103591981881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007844596103591981881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (82354336825000000000 : Int) * 3007844596103591981881 = (82354336825000000000 : Int) * 3007844596103591981881 := rfl
  have hBridge38 : ((q11EdgeS000G037082E0AtanReduced - ((q11EdgeS000G037082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082E0AtanReduced * ((q11EdgeS000G037082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082E0AtanDown_exact : rdn q11EdgeS000G037082E0AtanRatio = q11EdgeS000G037082E0AtanDown := by
  have hBridge1 : q11EdgeS000G037082E0AtanRatio = N3.frac (82354336825000000000) (3007844596103591981881) := rfl
  have hInt2 : 0 < (3007844596103591981881 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30104464523 : Int) * 3007844596103591981881 ≤ (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2770880799796176692237 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 < ((30104464523 : Int)+1) * 3007844596103591981881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236963796307415289643 rfl
  have hBridge5 : (rdn q11EdgeS000G037082E0AtanRatio) = N3.frac (30104464523) 1099511627776 := root129_rdn_cert (30104464523 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30104464523 : Int) * 1099511627776 = (30104464523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082E0AtanRatio) = q11EdgeS000G037082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082E0AtanUp_exact : rup q11EdgeS000G037082E0AtanRatio = q11EdgeS000G037082E0AtanUp := by
  have hBridge1 : q11EdgeS000G037082E0AtanRatio = N3.frac (82354336825000000000) (3007844596103591981881) := rfl
  have hInt2 : 0 < (3007844596103591981881 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30104464524 : Int)-1) * 3007844596103591981881 < (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2770880799796176692236 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 ≤ (30104464524 : Int) * 3007844596103591981881 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236963796307415289644 rfl
  have hBridge5 : (rup q11EdgeS000G037082E0AtanRatio) = N3.frac (30104464524) 1099511627776 := root129_rup_cert (30104464524 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082E0AtanUp = N3.frac (7526116131) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30104464524 : Int) * 274877906944 = (7526116131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082E0AtanRatio) = q11EdgeS000G037082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082E0AtanH0 : Rat := ((1277894426287273118825043471105597795393647433042144389598600816657780353550713154699781666140461242817434697219274378319579 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G037082E0AtanH1 : Rat := ((352279421417352129247804772164332754374102765603282853918583112667993227942078478282370835808930829 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G037082E0AtanH2 : Rat := ((174824250945030867575571406041956169989045606884717455394408982471392730059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G037082E0AtanH3 : Rat := ((144604350805962532512944404887410189881407479651599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G037082E0AtanH4 : Rat := ((13290027506702971831210175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G037082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082E0AtanP1 : Rat := ((906278784216565617529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G037082E0AtanP2 : Rat := ((821341234721056305067683076167717112065841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G037082E0AtanP3 : Rat := ((744364135629931759051669750732819841910546108566063353071726889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G037082E0AtanP4 : Rat := ((674601423853109307295464737678877170203784593398045452468044696493537868746719037281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G037082E0AtanP5 : Rat := ((611376958240359971577507398899671530074116961967237709881613236311164880381024542599755103905420138098649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G037082E0AtanP6 : Rat := ((554077966412095443267863169681733030404264050191203874558261469069234469419688007458516251147018544926602559580342380605618321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G037082E0AtanH6_exact : hsum (-q11EdgeS000G037082E0AtanDown ^ 2) 6 0 = q11EdgeS000G037082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge8 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (-906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082E0AtanH5_exact : hsum (-q11EdgeS000G037082E0AtanDown ^ 2) 5 1 = q11EdgeS000G037082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge8 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (-906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-906278784216565617529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH6)) = q11EdgeS000G037082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082E0AtanDown ^ 2) 5 0 q11EdgeS000G037082E0AtanH6 q11EdgeS000G037082E0AtanH5 q11EdgeS000G037082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7880299bbbbb3665 : q11EdgeS000G037082E0AtanH4 = N3.frac (13290027506702971831210175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanH4_exact : hsum (-q11EdgeS000G037082E0AtanDown ^ 2) 4 2 = q11EdgeS000G037082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge8 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (-906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E0AtanH4 = N3.frac (13290027506702971831210175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7880299bbbbb3665
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-906278784216565617529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-906278784216565617529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH5) = N3.frac (-906278784216565617529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-906278784216565617529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290027506702971831210175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH5)) = N3.frac (13290027506702971831210175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290027506702971831210175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290027506702971831210175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH5)) = q11EdgeS000G037082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082E0AtanDown ^ 2) 4 1 q11EdgeS000G037082E0AtanH5 q11EdgeS000G037082E0AtanH4 q11EdgeS000G037082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f51fcc19bf3b24f0 : q11EdgeS000G037082E0AtanH3 = N3.frac (144604350805962532512944404887410189881407479651599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanH3_exact : hsum (-q11EdgeS000G037082E0AtanDown ^ 2) 3 3 = q11EdgeS000G037082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge8 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (-906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E0AtanH3 = N3.frac (144604350805962532512944404887410189881407479651599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f51fcc19bf3b24f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082E0AtanH4 = N3.frac (13290027506702971831210175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7880299bbbbb3665
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-906278784216565617529 : Int) * (13290027506702971831210175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-12044469970979484174341935928832723504263157575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH4) = N3.frac (-12044469970979484174341935928832723504263157575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-12044469970979484174341935928832723504263157575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144604350805962532512944404887410189881407479651599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH4)) = N3.frac (144604350805962532512944404887410189881407479651599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144604350805962532512944404887410189881407479651599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144604350805962532512944404887410189881407479651599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH4)) = q11EdgeS000G037082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082E0AtanDown ^ 2) 3 2 q11EdgeS000G037082E0AtanH4 q11EdgeS000G037082E0AtanH3 q11EdgeS000G037082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bb7186f0f1c9a004 : q11EdgeS000G037082E0AtanH2 = N3.frac (174824250945030867575571406041956169989045606884717455394408982471392730059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanH2_exact : hsum (-q11EdgeS000G037082E0AtanDown ^ 2) 2 4 = q11EdgeS000G037082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge8 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (-906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E0AtanH2 = N3.frac (174824250945030867575571406041956169989045606884717455394408982471392730059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bb7186f0f1c9a004
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082E0AtanH3 = N3.frac (144604350805962532512944404887410189881407479651599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f51fcc19bf3b24f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-906278784216565617529 : Int) * (144604350805962532512944404887410189881407479651599 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-18721693605836210635009306318552615575059781193764291926006291315325553 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH3) = N3.frac (-18721693605836210635009306318552615575059781193764291926006291315325553) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-18721693605836210635009306318552615575059781193764291926006291315325553 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174824250945030867575571406041956169989045606884717455394408982471392730059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH3)) = N3.frac (174824250945030867575571406041956169989045606884717455394408982471392730059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174824250945030867575571406041956169989045606884717455394408982471392730059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174824250945030867575571406041956169989045606884717455394408982471392730059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH3)) = q11EdgeS000G037082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082E0AtanDown ^ 2) 2 3 q11EdgeS000G037082E0AtanH3 q11EdgeS000G037082E0AtanH2 q11EdgeS000G037082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_32537622dbac4cf2 : q11EdgeS000G037082E0AtanH1 = N3.frac (352279421417352129247804772164332754374102765603282853918583112667993227942078478282370835808930829) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanH1_exact : hsum (-q11EdgeS000G037082E0AtanDown ^ 2) 1 5 = q11EdgeS000G037082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge8 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (-906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E0AtanH1 = N3.frac (352279421417352129247804772164332754374102765603282853918583112667993227942078478282370835808930829) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32537622dbac4cf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082E0AtanH2 = N3.frac (174824250945030867575571406041956169989045606884717455394408982471392730059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bb7186f0f1c9a004
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-906278784216565617529 : Int) * (174824250945030867575571406041956169989045606884717455394408982471392730059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-158439509598034347373809353643344535343480585564853122678752622673026811727212471417908535604211 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH2) = N3.frac (-158439509598034347373809353643344535343480585564853122678752622673026811727212471417908535604211) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-158439509598034347373809353643344535343480585564853122678752622673026811727212471417908535604211 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352279421417352129247804772164332754374102765603282853918583112667993227942078478282370835808930829 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH2)) = N3.frac (352279421417352129247804772164332754374102765603282853918583112667993227942078478282370835808930829) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352279421417352129247804772164332754374102765603282853918583112667993227942078478282370835808930829 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352279421417352129247804772164332754374102765603282853918583112667993227942078478282370835808930829 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH2)) = q11EdgeS000G037082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082E0AtanDown ^ 2) 1 4 q11EdgeS000G037082E0AtanH2 q11EdgeS000G037082E0AtanH1 q11EdgeS000G037082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dd4ee55dcf3cd7ec : q11EdgeS000G037082E0AtanH0 = N3.frac (1277894426287273118825043471105597795393647433042144389598600816657780353550713154699781666140461242817434697219274378319579) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanH0_exact : hsum (-q11EdgeS000G037082E0AtanDown ^ 2) 0 6 = q11EdgeS000G037082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge8 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (-906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082E0AtanH0 = N3.frac (1277894426287273118825043471105597795393647433042144389598600816657780353550713154699781666140461242817434697219274378319579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd4ee55dcf3cd7ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082E0AtanH1 = N3.frac (352279421417352129247804772164332754374102765603282853918583112667993227942078478282370835808930829) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32537622dbac4cf2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-906278784216565617529 : Int) * (352279421417352129247804772164332754374102765603282853918583112667993227942078478282370835808930829 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-319263365746633054636519035893082399556934408321249252575564829840219347623236641892783733206983743337372907235630901541 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH1) = N3.frac (-319263365746633054636519035893082399556934408321249252575564829840219347623236641892783733206983743337372907235630901541) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-319263365746633054636519035893082399556934408321249252575564829840219347623236641892783733206983743337372907235630901541 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277894426287273118825043471105597795393647433042144389598600816657780353550713154699781666140461242817434697219274378319579 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH1)) = N3.frac (1277894426287273118825043471105597795393647433042144389598600816657780353550713154699781666140461242817434697219274378319579) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277894426287273118825043471105597795393647433042144389598600816657780353550713154699781666140461242817434697219274378319579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277894426287273118825043471105597795393647433042144389598600816657780353550713154699781666140461242817434697219274378319579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082E0AtanDown ^ 2)) * q11EdgeS000G037082E0AtanH1)) = q11EdgeS000G037082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082E0AtanDown ^ 2) 0 5 q11EdgeS000G037082E0AtanH1 q11EdgeS000G037082E0AtanH0 q11EdgeS000G037082E0AtanH1_exact hBridge33
theorem q11EdgeS000G037082E0AtanP0_exact : (q11EdgeS000G037082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G037082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_02fcd0a6f02b7cd4 : q11EdgeS000G037082E0AtanP1 = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanP1_exact : (q11EdgeS000G037082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G037082E0AtanP1 = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02fcd0a6f02b7cd4
  have hBridge2 : q11EdgeS000G037082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge10 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (906278784216565617529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E0AtanP0 * (q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (906278784216565617529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (906278784216565617529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082E0AtanP0 * (q11EdgeS000G037082E0AtanDown ^ 2)) = q11EdgeS000G037082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E0AtanDown ^ 2) 0 q11EdgeS000G037082E0AtanP0 q11EdgeS000G037082E0AtanP1 q11EdgeS000G037082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a4daf4ef01b3020e : q11EdgeS000G037082E0AtanP2 = N3.frac (821341234721056305067683076167717112065841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanP2_exact : (q11EdgeS000G037082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G037082E0AtanP2 = N3.frac (821341234721056305067683076167717112065841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a4daf4ef01b3020e
  have hBridge2 : q11EdgeS000G037082E0AtanP1 = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_02fcd0a6f02b7cd4
  have hBridge3 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge10 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (906278784216565617529 : Int) * (906278784216565617529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (821341234721056305067683076167717112065841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E0AtanP1 * (q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (821341234721056305067683076167717112065841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (821341234721056305067683076167717112065841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (821341234721056305067683076167717112065841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082E0AtanP1 * (q11EdgeS000G037082E0AtanDown ^ 2)) = q11EdgeS000G037082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E0AtanDown ^ 2) 1 q11EdgeS000G037082E0AtanP1 q11EdgeS000G037082E0AtanP2 q11EdgeS000G037082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_407ef07caabea915 : q11EdgeS000G037082E0AtanP3 = N3.frac (744364135629931759051669750732819841910546108566063353071726889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanP3_exact : (q11EdgeS000G037082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G037082E0AtanP3 = N3.frac (744364135629931759051669750732819841910546108566063353071726889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_407ef07caabea915
  have hBridge2 : q11EdgeS000G037082E0AtanP2 = N3.frac (821341234721056305067683076167717112065841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a4daf4ef01b3020e
  have hBridge3 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge10 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (821341234721056305067683076167717112065841 : Int) * (906278784216565617529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (744364135629931759051669750732819841910546108566063353071726889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E0AtanP2 * (q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (744364135629931759051669750732819841910546108566063353071726889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (744364135629931759051669750732819841910546108566063353071726889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (744364135629931759051669750732819841910546108566063353071726889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082E0AtanP2 * (q11EdgeS000G037082E0AtanDown ^ 2)) = q11EdgeS000G037082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E0AtanDown ^ 2) 2 q11EdgeS000G037082E0AtanP2 q11EdgeS000G037082E0AtanP3 q11EdgeS000G037082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4263df31b691fe9d : q11EdgeS000G037082E0AtanP4 = N3.frac (674601423853109307295464737678877170203784593398045452468044696493537868746719037281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanP4_exact : (q11EdgeS000G037082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G037082E0AtanP4 = N3.frac (674601423853109307295464737678877170203784593398045452468044696493537868746719037281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4263df31b691fe9d
  have hBridge2 : q11EdgeS000G037082E0AtanP3 = N3.frac (744364135629931759051669750732819841910546108566063353071726889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_407ef07caabea915
  have hBridge3 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge10 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (744364135629931759051669750732819841910546108566063353071726889 : Int) * (906278784216565617529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (674601423853109307295464737678877170203784593398045452468044696493537868746719037281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E0AtanP3 * (q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (674601423853109307295464737678877170203784593398045452468044696493537868746719037281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (674601423853109307295464737678877170203784593398045452468044696493537868746719037281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (674601423853109307295464737678877170203784593398045452468044696493537868746719037281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082E0AtanP3 * (q11EdgeS000G037082E0AtanDown ^ 2)) = q11EdgeS000G037082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E0AtanDown ^ 2) 3 q11EdgeS000G037082E0AtanP3 q11EdgeS000G037082E0AtanP4 q11EdgeS000G037082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4a59dbe65d78e1bc : q11EdgeS000G037082E0AtanP5 = N3.frac (611376958240359971577507398899671530074116961967237709881613236311164880381024542599755103905420138098649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanP5_exact : (q11EdgeS000G037082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G037082E0AtanP5 = N3.frac (611376958240359971577507398899671530074116961967237709881613236311164880381024542599755103905420138098649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a59dbe65d78e1bc
  have hBridge2 : q11EdgeS000G037082E0AtanP4 = N3.frac (674601423853109307295464737678877170203784593398045452468044696493537868746719037281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4263df31b691fe9d
  have hBridge3 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge10 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (674601423853109307295464737678877170203784593398045452468044696493537868746719037281 : Int) * (906278784216565617529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (611376958240359971577507398899671530074116961967237709881613236311164880381024542599755103905420138098649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E0AtanP4 * (q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (611376958240359971577507398899671530074116961967237709881613236311164880381024542599755103905420138098649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (611376958240359971577507398899671530074116961967237709881613236311164880381024542599755103905420138098649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (611376958240359971577507398899671530074116961967237709881613236311164880381024542599755103905420138098649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082E0AtanP4 * (q11EdgeS000G037082E0AtanDown ^ 2)) = q11EdgeS000G037082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E0AtanDown ^ 2) 4 q11EdgeS000G037082E0AtanP4 q11EdgeS000G037082E0AtanP5 q11EdgeS000G037082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_76690b8ffd8113b2 : q11EdgeS000G037082E0AtanP6 = N3.frac (554077966412095443267863169681733030404264050191203874558261469069234469419688007458516251147018544926602559580342380605618321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanP6_exact : (q11EdgeS000G037082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G037082E0AtanP6 = N3.frac (554077966412095443267863169681733030404264050191203874558261469069234469419688007458516251147018544926602559580342380605618321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_76690b8ffd8113b2
  have hBridge2 : q11EdgeS000G037082E0AtanP5 = N3.frac (611376958240359971577507398899671530074116961967237709881613236311164880381024542599755103905420138098649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a59dbe65d78e1bc
  have hBridge3 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30104464523 : Int) * (30104464523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (906278784216565617529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082E0AtanDown ^ 2) = (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanDown) := pow_two q11EdgeS000G037082E0AtanDown
  have hBridge10 : (q11EdgeS000G037082E0AtanDown ^ 2) = N3.frac (906278784216565617529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (611376958240359971577507398899671530074116961967237709881613236311164880381024542599755103905420138098649 : Int) * (906278784216565617529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (554077966412095443267863169681733030404264050191203874558261469069234469419688007458516251147018544926602559580342380605618321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082E0AtanP5 * (q11EdgeS000G037082E0AtanDown ^ 2)) = N3.frac (554077966412095443267863169681733030404264050191203874558261469069234469419688007458516251147018544926602559580342380605618321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (554077966412095443267863169681733030404264050191203874558261469069234469419688007458516251147018544926602559580342380605618321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (554077966412095443267863169681733030404264050191203874558261469069234469419688007458516251147018544926602559580342380605618321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082E0AtanP5 * (q11EdgeS000G037082E0AtanDown ^ 2)) = q11EdgeS000G037082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082E0AtanDown ^ 2) 5 q11EdgeS000G037082E0AtanP5 q11EdgeS000G037082E0AtanP6 q11EdgeS000G037082E0AtanP5_exact hBridge19
def q11EdgeS000G037082E0AtanSeries : QI := ⟨((604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211 : Rat) / (6435 * 2 ^ 520)), ((604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G037082E0AtanShifted : QI := ⟨((604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211 : Rat) / (6435 * 2 ^ 520)), ((604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G037082E0AtanPositive : QI := ⟨((650221664049161478248615266154053647229898489843336026088877316653702231517622394549343501271401407421234360611199587990617335896557136748539380854077883618906297498241281151 : Rat) / (122737884521484375 * 2 ^ 520)), ((650221664049544635064110456977499775802452853605250073006481456987245445082171631409317098270276902383350908697588371836890754981825386124505496197113095399722657679670825857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G037082E0AtanValue : QI := ⟨((1697011880939 : Rat) / 1099511627776), ((1697011880941 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_88d7bbdbfb874ab5 : q11EdgeS000G037082E0AtanSeries.lo = N3.frac (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1657d50dcef045bc : q11EdgeS000G037082E0AtanSeries.hi = N3.frac (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanSeries_exact : atser q11EdgeS000G037082E0AtanRatio = q11EdgeS000G037082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082E0AtanRatio q11EdgeS000G037082E0AtanDown q11EdgeS000G037082E0AtanUp q11EdgeS000G037082E0AtanH0 q11EdgeS000G037082E0AtanP6 q11EdgeS000G037082E0AtanSeries
    q11EdgeS000G037082E0AtanDown_exact q11EdgeS000G037082E0AtanUp_exact q11EdgeS000G037082E0AtanH0_exact q11EdgeS000G037082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E0AtanDown = N3.frac (30104464523) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082E0AtanUp = N3.frac (7526116131) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G037082E0AtanH0 = N3.frac (1277894426287273118825043471105597795393647433042144389598600816657780353550713154699781666140461242817434697219274378319579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd4ee55dcf3cd7ec
  have hBridge7 : q11EdgeS000G037082E0AtanP6 = N3.frac (554077966412095443267863169681733030404264050191203874558261469069234469419688007458516251147018544926602559580342380605618321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_76690b8ffd8113b2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30104464523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30104464523 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (30104464523 : Int) * (1277894426287273118825043471105597795393647433042144389598600816657780353550713154699781666140461242817434697219274378319579 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (38470327420304652212080084619831244418135071967587253740514568495512976085393841247008987884171345819253951408306892273924646361795817 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanH0) = N3.frac (38470327420304652212080084619831244418135071967587253740514568495512976085393841247008987884171345819253951408306892273924646361795817) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30104464523 : Int) * (554077966412095443267863169681733030404264050191203874558261469069234469419688007458516251147018544926602559580342380605618321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16680220482828912869947345977702061214962447446905388408299324692152630915413726018263461876874377842965988393807410965135199999023325883 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanP6) = N3.frac (16680220482828912869947345977702061214962447446905388408299324692152630915413726018263461876874377842965988393807410965135199999023325883) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16680220482828912869947345977702061214962447446905388408299324692152630915413726018263461876874377842965988393807410965135199999023325883 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16680220482828912869947345977702061214962447446905388408299324692152630915413726018263461876874377842965988393807410965135199999023325883 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanP6) / (13 : Rat)) = N3.frac (16680220482828912869947345977702061214962447446905388408299324692152630915413726018263461876874377842965988393807410965135199999023325883) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((38470327420304652212080084619831244418135071967587253740514568495512976085393841247008987884171345819253951408306892273924646361795817 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16680220482828912869947345977702061214962447446905388408299324692152630915413726018263461876874377842965988393807410965135199999023325883 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanH0) - ((q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanP6) / (13 : Rat))) = N3.frac (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((38470327420304652212080084619831244418135071967587253740514568495512976085393841247008987884171345819253951408306892273924646361795817 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16680220482828912869947345977702061214962447446905388408299324692152630915413726018263461876874377842965988393807410965135199999023325883 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (604601037396654278482481598042823065329717519526331672577333052660692347839943619348819377655557262923936725692446706747613439313830183505538352970701397567381 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanH0) + ((q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanP6) / (13 : Rat))) = N3.frac (604601037396654278482481598042823065329717519526331672577333052660692347839943619348819377655557262923936725692446706747613439313830183505538352970701397567381) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7526116131 : Int) * 1099511627776 - (30104464523 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G037082E0AtanUp - q11EdgeS000G037082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((604601037396654278482481598042823065329717519526331672577333052660692347839943619348819377655557262923936725692446706747613439313830183505538352970701397567381 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanH0) + ((q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G037082E0AtanUp - q11EdgeS000G037082E0AtanDown)) = N3.frac (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082E0AtanSeries.lo = N3.frac (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88d7bbdbfb874ab5
  have hBridge52 : q11EdgeS000G037082E0AtanSeries.hi = N3.frac (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1657d50dcef045bc
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanH0) - ((q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanP6) / (13 : Rat))) = q11EdgeS000G037082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanH0) + ((q11EdgeS000G037082E0AtanDown * q11EdgeS000G037082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G037082E0AtanUp - q11EdgeS000G037082E0AtanDown)) = q11EdgeS000G037082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8d923d2774284d9b : q11EdgeS000G037082E0AtanShifted.lo = N3.frac (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c42a86dd1d7e47d : q11EdgeS000G037082E0AtanShifted.hi = N3.frac (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanShifted_exact : atanS q11EdgeS000G037082E0AtanReduced = q11EdgeS000G037082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082E0AtanReduced q11EdgeS000G037082E0AtanRatio q11EdgeS000G037082E0AtanIndex q11EdgeS000G037082E0AtanSeries q11EdgeS000G037082E0AtanShifted
    q11EdgeS000G037082E0AtanIndex_exact q11EdgeS000G037082E0AtanRatio_exact q11EdgeS000G037082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E0AtanSeries.lo = N3.frac (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88d7bbdbfb874ab5
  have hBridge5 : q11EdgeS000G037082E0AtanSeries.hi = N3.frac (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1657d50dcef045bc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082E0AtanSeries.lo) = N3.frac (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082E0AtanSeries.hi) = N3.frac (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082E0AtanShifted.lo = N3.frac (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d923d2774284d9b
  have hBridge17 : q11EdgeS000G037082E0AtanShifted.hi = N3.frac (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c42a86dd1d7e47d
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082E0AtanSeries.lo) = q11EdgeS000G037082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082E0AtanSeries.hi) = q11EdgeS000G037082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b14c5f83ba2e6880 : q11EdgeS000G037082E0AtanPositive.lo = N3.frac (650221664049161478248615266154053647229898489843336026088877316653702231517622394549343501271401407421234360611199587990617335896557136748539380854077883618906297498241281151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdadb2ddd30b88d3 : q11EdgeS000G037082E0AtanPositive.hi = N3.frac (650221664049544635064110456977499775802452853605250073006481456987245445082171631409317098270276902383350908697588371836890754981825386124505496197113095399722657679670825857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082E0AtanPositive_exact : atanP q11EdgeS000G037082E0AtanMagnitude = q11EdgeS000G037082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082E0AtanMagnitude q11EdgeS000G037082E0AtanReduced q11EdgeS000G037082E0AtanShifted q11EdgeS000G037082E0AtanPositive
    q11EdgeS000G037082E0AtanReduced_exact q11EdgeS000G037082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E0AtanMagnitude = N3.frac (3007844596103591981881) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (1 : Int) * 82354336825000000000 < (3007844596103591981881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2925490259278591981880 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082E0AtanShifted.lo = N3.frac (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d923d2774284d9b
  have hBridge24 : q11EdgeS000G037082E0AtanShifted.hi = N3.frac (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c42a86dd1d7e47d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (604601037416742730403765008051763643503436544703823901625382142016471022875132886488124569421031432697150296526860193049379690932162391229034573086647374849941 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (650221664049161478248615266154053647229898489843336026088877316653702231517622394549343501271401407421234360611199587990617335896557136748539380854077883618906297498241281151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082E0AtanShifted.hi) = N3.frac (650221664049161478248615266154053647229898489843336026088877316653702231517622394549343501271401407421234360611199587990617335896557136748539380854077883618906297498241281151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (604601037396654278465968179764822441588469647008406631974520229688256013315727287903588273049297674165855898434341072683077110803960846650054504971668304943211 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (650221664049544635064110456977499775802452853605250073006481456987245445082171631409317098270276902383350908697588371836890754981825386124505496197113095399722657679670825857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082E0AtanShifted.lo) = N3.frac (650221664049544635064110456977499775802452853605250073006481456987245445082171631409317098270276902383350908697588371836890754981825386124505496197113095399722657679670825857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082E0AtanPositive.lo = N3.frac (650221664049161478248615266154053647229898489843336026088877316653702231517622394549343501271401407421234360611199587990617335896557136748539380854077883618906297498241281151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b14c5f83ba2e6880
  have hBridge46 : q11EdgeS000G037082E0AtanPositive.hi = N3.frac (650221664049544635064110456977499775802452853605250073006481456987245445082171631409317098270276902383350908697588371836890754981825386124505496197113095399722657679670825857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdadb2ddd30b88d3
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (650221664049161478248615266154053647229898489843336026088877316653702231517622394549343501271401407421234360611199587990617335896557136748539380854077883618906297498241281151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (650221664049161478248615266154053647229898489843336026088877316653702231517622394549343501271401407421234360611199587990617335896557136748539380854077883618906297498241281151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082E0AtanShifted.hi) = q11EdgeS000G037082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (650221664049544635064110456977499775802452853605250073006481456987245445082171631409317098270276902383350908697588371836890754981825386124505496197113095399722657679670825857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (650221664049544635064110456977499775802452853605250073006481456987245445082171631409317098270276902383350908697588371836890754981825386124505496197113095399722657679670825857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082E0AtanShifted.lo) = q11EdgeS000G037082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082E0AtanValue_exact : atanI q11EdgeS000G037082E0AtanArgument = q11EdgeS000G037082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082E0AtanArgument q11EdgeS000G037082E0AtanMagnitude q11EdgeS000G037082E0AtanPositive q11EdgeS000G037082E0AtanValue
    q11EdgeS000G037082E0AtanMagnitude_exact q11EdgeS000G037082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E0AtanArgument = N3.frac (3007844596103591981881) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (0 : Int) * 82354336825000000000 ≤ (3007844596103591981881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007844596103591981881 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082E0AtanPositive.lo = N3.frac (650221664049161478248615266154053647229898489843336026088877316653702231517622394549343501271401407421234360611199587990617335896557136748539380854077883618906297498241281151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b14c5f83ba2e6880
  have hBridge10 : q11EdgeS000G037082E0AtanPositive.hi = N3.frac (650221664049544635064110456977499775802452853605250073006481456987245445082171631409317098270276902383350908697588371836890754981825386124505496197113095399722657679670825857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdadb2ddd30b88d3
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1697011880939 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (650221664049161478248615266154053647229898489843336026088877316653702231517622394549343501271401407421234360611199587990617335896557136748539380854077883618906297498241281151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 227526828523482101790653998250139328974889860254462774803815493352791135553177327186093468814828021399753161021547971632296612458815350837221807726515774308587535535676850176 rfl
  have hInt13 : (650221664049161478248615266154053647229898489843336026088877316653702231517622394549343501271401407421234360611199587990617335896557136748539380854077883618906297498241281151 : Int) * 1099511627776 < ((1697011880939 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 193758542712751356880043515731572681915391971071279663602684105721181284044104288027383392067515843625565955225669009506589648458640099248741573774236916891412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G037082E0AtanPositive.lo) = N3.frac (1697011880939) 1099511627776 := root129_rdn_cert (1697011880939 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1697011880941 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (650221664049544635064110456977499775802452853605250073006481456987245445082171631409317098270276902383350908697588371836890754981825386124505496197113095399722657679670825857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 227526831185834404906947136923059136198748668703284024528550214274353383564044328588040515286937397065943641179432160497728164519759594191272755836050996323696921888300204031 rfl
  have hInt17 : (650221664049544635064110456977499775802452853605250073006481456987245445082171631409317098270276902383350908697588371836890754981825386124505496197113095399722657679670825857 : Int) * 1099511627776 ≤ (1697011880941 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 193758540050399053763750377058652874691533162622458413877949384799619036033237286625436345595406467959375475067784820641158096397695855894690625664701694876303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G037082E0AtanPositive.hi) = N3.frac (1697011880941) 1099511627776 := root129_rup_cert (1697011880941 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082E0AtanValue.lo = N3.frac (1697011880939) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G037082E0AtanValue.hi = N3.frac (1697011880941) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697011880939 : Int) * 1099511627776 = (1697011880939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082E0AtanPositive.lo) = q11EdgeS000G037082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697011880941 : Int) * 1099511627776 = (1697011880941 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082E0AtanPositive.hi) = q11EdgeS000G037082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082E0 : EV := ⟨⟨((-105892012611 : Rat) / 549755813888), ((-211784024959 : Rat) / 1099511627776)⟩, ⟨((482480822075 : Rat) / 549755813888), ((964961644259 : Rat) / 1099511627776)⟩, ⟨((1697011880939 : Rat) / 1099511627776), ((1697011880941 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G037082E0AtU_exact : edge q11EdgeS000G037082E0U q11EdgeS000G037082Y = q11EdgeS000G037082E0 := by
  refine q11Edge082_exact q11EdgeS000G037082E0U q11EdgeS000G037082Y q11EdgeS000G037082E0LogArgument q11EdgeS000G037082E0AtanArgument q11EdgeS000G037082E0LogValue q11EdgeS000G037082E0AtanValue q11EdgeS000G037082E0
    q11EdgeS000G037082E0LogArgument_exact q11EdgeS000G037082E0AtanArgument_exact q11EdgeS000G037082E0LogValue_exact q11EdgeS000G037082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082E0U = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge5 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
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
  have hInt17 : 0 < (1251034646447456845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251034646447456844999 rfl
  have hInt18 : (0 : Int) * 1251034646447456845000 ≤ (3007844596103591981881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007844596103591981881 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082E0LogValue.lo = N3.frac (482480822075) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G037082E0LogValue.hi = N3.frac (964961644259) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (482480822075 : Int) * (549755813888 : Int) = (482480822075 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.lo) = N3.frac (482480822075) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (964961644259 : Int) * (1099511627776 : Int) = (964961644259 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.hi) = N3.frac (964961644259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082E0AtanValue.lo = N3.frac (1697011880939) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G037082E0AtanValue.hi = N3.frac (1697011880941) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((482480822075 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67274991813 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.lo) - (1 : Rat)) = N3.frac (-67274991813) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687763570259807965650731663360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007844596103591981881 : Int) * (-67274991813 : Int) * (687763570259807965650731663360000 : Int) = (-202352720577645442280936719340253 : Int) * 1251034646447456845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.lo) - (1 : Rat))) = N3.frac (-202352720577645442280936719340253) (687763570259807965650731663360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (1697011880939 : Int) * (4298522314123799785317072896 : Int) = (436738400121491260245859375 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082E0AtanValue.lo) = N3.frac (436738400121491260245859375) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687763570259807965650731663360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687763570259807965650731663360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-202352720577645442280936719340253 : Int) * 4298522314123799785317072896 + (436738400121491260245859375 : Int) * 687763570259807965650731663360000) * (687763570259807965650731663360000 : Int) = (-132474576558206840641599219340253 : Int) * 687763570259807965650731663360000 * 4298522314123799785317072896 := rfl
  have hBridge57 : ((q11EdgeS000G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082E0AtanValue.lo)) = N3.frac (-132474576558206840641599219340253) (687763570259807965650731663360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((964961644259 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134549983517 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.hi) - (1 : Rat)) = N3.frac (-134549983517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007844596103591981881 : Int) * (-134549983517 : Int) * (1375527140519615931301463326720000 : Int) = (-404705440827435823586581912655477 : Int) * 1251034646447456845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.hi) - (1 : Rat))) = N3.frac (-404705440827435823586581912655477) (1375527140519615931301463326720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (330655562624907675793620992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (1697011880941 : Int) * (330655562624907675793620992 : Int) = (33595261547846613450078125 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082E0AtanValue.hi) = N3.frac (33595261547846613450078125) (330655562624907675793620992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (330655562624907675793620992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-404705440827435823586581912655477 : Int) * 330655562624907675793620992 + (33595261547846613450078125 : Int) * 1375527140519615931301463326720000) * (1375527140519615931301463326720000 : Int) = (-264949152788393911634256912655477 : Int) * 1375527140519615931301463326720000 * 330655562624907675793620992 := rfl
  have hBridge77 : ((q11EdgeS000G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082E0AtanValue.hi)) = N3.frac (-264949152788393911634256912655477) (1375527140519615931301463326720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687763570259807965650731663360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-211784025222 : Int) * 687763570259807965650731663360000 ≤ (-132474576558206840641599219340253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225604324708074359175816436252672 rfl
  have hInt80 : (-132474576558206840641599219340253 : Int) * 1099511627776 < ((-211784025222 : Int)+1) * 687763570259807965650731663360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462159245551733606474915227107327 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082E0AtanValue.lo))) = N3.frac (-211784025222) 1099511627776 := root129_rdn_cert (-211784025222 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375527140519615931301463326720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-211784024959 : Int)-1) * 1375527140519615931301463326720000 < (-264949152788393911634256912655477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 724648702693032072589343979470847 rfl
  have hInt84 : (-264949152788393911634256912655477 : Int) * 1099511627776 ≤ (-211784024959 : Int) * 1375527140519615931301463326720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 650878437826583858712119347249152 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082E0AtanValue.hi))) = N3.frac (-211784024959) 1099511627776 := root129_rup_cert (-211784024959 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082E0.g.lo = N3.frac (-105892012611) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-211784025222 : Int) * 549755813888 = (-105892012611 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082E0AtanValue.lo))) = q11EdgeS000G037082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082E0.g.hi = N3.frac (-211784024959) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-211784024959 : Int) * 1099511627776 = (-211784024959 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082E0AtanValue.hi))) = q11EdgeS000G037082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082E0.l.lo = N3.frac (482480822075) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (482480822075 : Int) * 549755813888 = (482480822075 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.lo) = q11EdgeS000G037082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082E0.l.hi = N3.frac (964961644259) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (964961644259 : Int) * 1099511627776 = (964961644259 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082E0LogValue.hi) = q11EdgeS000G037082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082E0.a.lo = N3.frac (1697011880939) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1697011880939 : Int) * 1099511627776 = (1697011880939 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G037082E0AtanValue.lo = q11EdgeS000G037082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082E0.a.hi = N3.frac (1697011880941) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1697011880941 : Int) * 1099511627776 = (1697011880941 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G037082E0AtanValue.hi = q11EdgeS000G037082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082E0_exact : edge (q11EdgeS000G037082X) q11EdgeS000G037082Y = q11EdgeS000G037082E0 := by
  rw [q11EdgeS000G037082E0U_exact]
  exact q11EdgeS000G037082E0AtU_exact

end Li2Lean.P0.Q11Data
end
