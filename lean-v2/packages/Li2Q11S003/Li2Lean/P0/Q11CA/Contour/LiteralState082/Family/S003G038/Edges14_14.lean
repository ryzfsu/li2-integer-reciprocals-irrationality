/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G038.Coordinates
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
def q11EdgeS003G038082E0U : Rat := ((11988479640156226010281 : Rat) / 5289749399758814845000)
def q11EdgeS003G038082E0LogArgument : Rat := ((151321018218816358930331304923968319117698961 : Rat) / 27981448712248741942157856278992374025000000)
def q11EdgeS003G038082E0AtanArgument : Rat := ((11988479640156226010281 : Rat) / 2756333458850000000000)
theorem q11EdgeS003G038082E0U_exact : q11EdgeS003G038082X = q11EdgeS003G038082E0U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082E0U = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11988479640156226010281 : Int) * 5289749399758814845000 = (11988479640156226010281 : Int) * 5289749399758814845000 := rfl
  have hBridge6 : q11EdgeS003G038082X = q11EdgeS003G038082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G038082E0LogArgument_exact : q11EdgeS003G038082E0U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082E0LogArgument := by
  have hBridge1 : q11EdgeS003G038082E0U = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hInt2 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11988479640156226010281 : Int) * (11988479640156226010281 : Int) * (27981448712248741942157856278992374025000000 : Int) = (143723644082440354287008804923968319117698961 : Int) * 5289749399758814845000 * 5289749399758814845000 := rfl
  have hBridge6 : (q11EdgeS003G038082E0U * q11EdgeS003G038082E0U) = N3.frac (143723644082440354287008804923968319117698961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0U ^ 2) = (q11EdgeS003G038082E0U * q11EdgeS003G038082E0U) := pow_two q11EdgeS003G038082E0U
  have hBridge8 : (q11EdgeS003G038082E0U ^ 2) = N3.frac (143723644082440354287008804923968319117698961) (27981448712248741942157856278992374025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt10 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1119257948489949677686314251159694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (551266691770000000 : Int) * (551266691770000000 : Int) * (1119257948489949677686314251159694961 : Int) = (303894965455040185732900000000000000 : Int) * 1057949879951762969 * 1057949879951762969 := rfl
  have hBridge14 : (q11EdgeS003G038082Y * q11EdgeS003G038082Y) = N3.frac (303894965455040185732900000000000000) (1119257948489949677686314251159694961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G038082Y ^ 2) = (q11EdgeS003G038082Y * q11EdgeS003G038082Y) := pow_two q11EdgeS003G038082Y
  have hBridge16 : (q11EdgeS003G038082Y ^ 2) = N3.frac (303894965455040185732900000000000000) (1119257948489949677686314251159694961) := hBridge15.trans hBridge14
  have hInt17 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1119257948489949677686314251159694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((143723644082440354287008804923968319117698961 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 27981448712248741942157856278992374025000000) * (27981448712248741942157856278992374025000000 : Int) = (151321018218816358930331304923968319117698961 : Int) * 27981448712248741942157856278992374025000000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082E0U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (151321018218816358930331304923968319117698961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082E0LogArgument = N3.frac (151321018218816358930331304923968319117698961) (27981448712248741942157856278992374025000000) := rfl
  have hInt23 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151321018218816358930331304923968319117698961 : Int) * 27981448712248741942157856278992374025000000 = (151321018218816358930331304923968319117698961 : Int) * 27981448712248741942157856278992374025000000 := rfl
  have hBridge26 : ((q11EdgeS003G038082E0U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082E0AtanArgument_exact : q11EdgeS003G038082E0U / q11EdgeS003G038082Y = q11EdgeS003G038082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G038082E0U = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11988479640156226010281 : Int) * 1057949879951762969 * (2756333458850000000000 : Int) = (11988479640156226010281 : Int) * 5289749399758814845000 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082E0U / q11EdgeS003G038082Y) = N3.frac (11988479640156226010281) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082E0AtanArgument = N3.frac (11988479640156226010281) (2756333458850000000000) := rfl
  have hInt10 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11988479640156226010281 : Int) * 2756333458850000000000 = (11988479640156226010281 : Int) * 2756333458850000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082E0U / q11EdgeS003G038082Y) = q11EdgeS003G038082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082E0LogK : Int := 3
def q11EdgeS003G038082E0LogDown : Rat := ((371628406309 : Rat) / 549755813888)
def q11EdgeS003G038082E0LogUp : Rat := ((743256812619 : Rat) / 1099511627776)
def q11EdgeS003G038082E0LogY : Rat := ((-178127407579 : Rat) / 921384220197)
theorem q11EdgeS003G038082E0LogK_exact : logRed q11EdgeS003G038082E0LogArgument = q11EdgeS003G038082E0LogK := by
  have hBridge1 : q11EdgeS003G038082E0LogArgument = N3.frac (151321018218816358930331304923968319117698961) (27981448712248741942157856278992374025000000) := rfl
  have hInt2 : (27981448712248741942157856278992374025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7185379149872567492743241365842687570793359 : Int) * 151321018218816358930331304923968319117698961 + (38857848299005699091720401922606497443241012 : Int) * 27981448712248741942157856278992374025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082E0LogArgument.num = (151321018218816358930331304923968319117698961 : Int) ∧ q11EdgeS003G038082E0LogArgument.den = (27981448712248741942157856278992374025000000 : Nat) := N3.canonical hInt2 (-7185379149872567492743241365842687570793359) (38857848299005699091720401922606497443241012) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 151321018218816358930331304923968319117698961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (151321018218816358930331304923968319117698961 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 151321018218816358930331304923968319117698961 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27981448712248741942157856278992374025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27981448712248741942157856278992374025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27981448712248741942157856278992374025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (111925794848994967768631425115969496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151321018218816358930331304923968319117698961 : Int) * 1 * (111925794848994967768631425115969496100000000 : Int) = (151321018218816358930331304923968319117698961 : Int) * 27981448712248741942157856278992374025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082E0LogArgument / pow2z (2 : Int)) = N3.frac (151321018218816358930331304923968319117698961) (111925794848994967768631425115969496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (111925794848994967768631425115969496100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111925794848994967768631425115969496099999999 rfl
  have hInt41 : (4 : Int) * 111925794848994967768631425115969496100000000 < (151321018218816358930331304923968319117698961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6259875260469205716468214308026972953096882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G038082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G038082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 151321018218816358930331304923968319117698961 : Int) - (Nat.log2 27981448712248741942157856278992374025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G038082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G038082E0LogDown_exact : rdn (q11EdgeS003G038082E0LogArgument / pow2z q11EdgeS003G038082E0LogK) = q11EdgeS003G038082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G038082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G038082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E0LogArgument = N3.frac (151321018218816358930331304923968319117698961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223851589697989935537262850231938992200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151321018218816358930331304923968319117698961 : Int) * 1 * (223851589697989935537262850231938992200000000 : Int) = (151321018218816358930331304923968319117698961 : Int) * 27981448712248741942157856278992374025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E0LogArgument / pow2z q11EdgeS003G038082E0LogK) = N3.frac (151321018218816358930331304923968319117698961) (223851589697989935537262850231938992200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (223851589697989935537262850231938992200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (743256812618 : Int) * 223851589697989935537262850231938992200000000 ≤ (151321018218816358930331304923968319117698961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92202230636773824469733106152641161053940736 rfl
  have hInt18 : (151321018218816358930331304923968319117698961 : Int) * 1099511627776 < ((743256812618 : Int)+1) * 223851589697989935537262850231938992200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131649359061216111067529744079297831146059263 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082E0LogArgument / pow2z q11EdgeS003G038082E0LogK)) = N3.frac (743256812618) 1099511627776 := root129_rdn_cert (743256812618 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082E0LogDown = N3.frac (371628406309) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (743256812618 : Int) * 549755813888 = (371628406309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082E0LogArgument / pow2z q11EdgeS003G038082E0LogK)) = q11EdgeS003G038082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082E0LogUp_exact : rup (q11EdgeS003G038082E0LogArgument / pow2z q11EdgeS003G038082E0LogK) = q11EdgeS003G038082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G038082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G038082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E0LogArgument = N3.frac (151321018218816358930331304923968319117698961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223851589697989935537262850231938992200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151321018218816358930331304923968319117698961 : Int) * 1 * (223851589697989935537262850231938992200000000 : Int) = (151321018218816358930331304923968319117698961 : Int) * 27981448712248741942157856278992374025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E0LogArgument / pow2z q11EdgeS003G038082E0LogK) = N3.frac (151321018218816358930331304923968319117698961) (223851589697989935537262850231938992200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (223851589697989935537262850231938992200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((743256812619 : Int)-1) * 223851589697989935537262850231938992200000000 < (151321018218816358930331304923968319117698961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92202230636773824469733106152641161053940735 rfl
  have hInt18 : (151321018218816358930331304923968319117698961 : Int) * 1099511627776 ≤ (743256812619 : Int) * 223851589697989935537262850231938992200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131649359061216111067529744079297831146059264 rfl
  have hBridge19 : (rup (q11EdgeS003G038082E0LogArgument / pow2z q11EdgeS003G038082E0LogK)) = N3.frac (743256812619) 1099511627776 := root129_rup_cert (743256812619 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082E0LogUp = N3.frac (743256812619) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (743256812619 : Int) * 1099511627776 = (743256812619 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082E0LogArgument / pow2z q11EdgeS003G038082E0LogK)) = q11EdgeS003G038082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082E0LogY_exact : logCoordinate q11EdgeS003G038082E0LogDown = q11EdgeS003G038082E0LogY := by
  have hBridge1 : q11EdgeS003G038082E0LogDown = N3.frac (371628406309) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((371628406309 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-178127407579 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082E0LogDown - (1 : Rat)) = N3.frac (-178127407579) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((371628406309 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (921384220197 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082E0LogDown + (1 : Rat)) = N3.frac (921384220197) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-178127407579 : Int) * 549755813888 * (921384220197 : Int) = (-178127407579 : Int) * 549755813888 * (921384220197 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082E0LogDown - (1 : Rat)) / (q11EdgeS003G038082E0LogDown + (1 : Rat))) = N3.frac (-178127407579) (921384220197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082E0LogDown = ((q11EdgeS003G038082E0LogDown - (1 : Rat)) / (q11EdgeS003G038082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082E0LogDown = N3.frac (-178127407579) (921384220197) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt23 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-178127407579 : Int) * 921384220197 = (-178127407579 : Int) * 921384220197 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082E0LogDown = q11EdgeS003G038082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082E0LogH0 : Rat := ((744314897714652237980057411655764885183929939137168218625070584286312844750976741018917935429205545062271902405758007668 : Rat) / 734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415)
def q11EdgeS003G038082E0LogH1 : Rat := ((295220779271301140783131814352498751249681105600058225928180256422968014612814111561182906946333 : Rat) / 865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935)
def q11EdgeS003G038082E0LogH2 : Rat := ((209557669806191596462286779026391180897162934862078342586046815565310368 : Rat) / 1019749193782749216791406244386860353508845103590436514703107257425915215)
def q11EdgeS003G038082E0LogH3 : Rat := ((35347884064230760460336185526416299914922072865 : Rat) / 240238067646110070130219827488835664709320792827)
def q11EdgeS003G038082E0LogH4 : Rat := ((32404047318133697945044 : Rat) / 282982960409344594239603)
def q11EdgeS003G038082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082E0LogP1 : Rat := ((31729373330815186641241 : Rat) / 848948881228033782718809)
def q11EdgeS003G038082E0LogP2 : Rat := ((1006753131966246011447793456265117782842020081 : Rat) / 720714202938330210390659482466506994127962378481)
def q11EdgeS003G038082E0LogP3 : Rat := ((31943645976124468360056913694822589171449783555230086899149864760521 : Rat) / 611849516269649530074843746632116212105307062154261908821864354455549129)
def q11EdgeS003G038082E0LogP4 : Rat := ((1013551868723845556616287164911207190856628601529639467418352568963848389257358500807246561 : Rat) / 519428962317032622468856098050942448595898665760030270836794846576057538760897562534514691867361)
def q11EdgeS003G038082E0LogP5 : Rat := ((32159365632884280282728357630218222498670436663002801637281201706572955700361072709754486525944496641214938022201 : Rat) / 440968636436483363216289486683469208307423411687933965927806849757010961495451930355052179817364828121991942335787893049)
def q11EdgeS003G038082E0LogP6 : Rat := ((1020396518247972939033758192929853042749481560599099663836726573214954664684517536797178063297356211116855118101367768475204016680191441 : Rat) / 374359830559404125004552049374557931075950959430019258973097053034118638696495907296463052452210113180604864289761632779192761449220340932658641)
theorem q11EdgeS003G038082E0LogH6_exact : hsum (q11EdgeS003G038082E0LogY ^ 2) 6 0 = q11EdgeS003G038082E0LogH6 := by
  have hBridge1 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt2 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge6 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge8 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082E0LogH5_exact : hsum (q11EdgeS003G038082E0LogY ^ 2) 5 1 = q11EdgeS003G038082E0LogH5 := by
  have hBridge1 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt2 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge6 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge8 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31729373330815186641241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 848948881228033782718809 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH6)) = q11EdgeS003G038082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082E0LogY ^ 2) 5 0 q11EdgeS003G038082E0LogH6 q11EdgeS003G038082E0LogH5 q11EdgeS003G038082E0LogH6_exact hBridge32
theorem q11EdgeS003G038082E0LogH4_exact : hsum (q11EdgeS003G038082E0LogY ^ 2) 4 2 = q11EdgeS003G038082E0LogH4 := by
  have hBridge1 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt2 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge6 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge8 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E0LogH4 = N3.frac (32404047318133697945044) (282982960409344594239603) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31729373330815186641241 : Int) * (1 : Int) * (848948881228033782718809 : Int) = (2884488484619562421931 : Int) * 848948881228033782718809 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH5) = N3.frac (2884488484619562421931) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (282982960409344594239603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 848948881228033782718809 + (2884488484619562421931 : Int) * 9) * (282982960409344594239603 : Int) = (32404047318133697945044 : Int) * 9 * 848948881228033782718809 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH5)) = N3.frac (32404047318133697945044) (282982960409344594239603) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (282982960409344594239603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (282982960409344594239603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32404047318133697945044 : Int) * 282982960409344594239603 = (32404047318133697945044 : Int) * 282982960409344594239603 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH5)) = q11EdgeS003G038082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082E0LogY ^ 2) 4 1 q11EdgeS003G038082E0LogH5 q11EdgeS003G038082E0LogH4 q11EdgeS003G038082E0LogH5_exact hBridge32
theorem q11EdgeS003G038082E0LogH3_exact : hsum (q11EdgeS003G038082E0LogY ^ 2) 3 3 = q11EdgeS003G038082E0LogH3 := by
  have hBridge1 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt2 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge6 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge8 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E0LogH3 = N3.frac (35347884064230760460336185526416299914922072865) (240238067646110070130219827488835664709320792827) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082E0LogH4 = N3.frac (32404047318133697945044) (282982960409344594239603) := rfl
  have hInt19 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (282982960409344594239603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (240238067646110070130219827488835664709320792827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31729373330815186641241 : Int) * (32404047318133697945044 : Int) * (240238067646110070130219827488835664709320792827 : Int) = (1028160114786464727447638742296919242161959604 : Int) * 848948881228033782718809 * 282982960409344594239603 := rfl
  have hBridge23 : ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH4) = N3.frac (1028160114786464727447638742296919242161959604) (240238067646110070130219827488835664709320792827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (240238067646110070130219827488835664709320792827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (240238067646110070130219827488835664709320792827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 240238067646110070130219827488835664709320792827 + (1028160114786464727447638742296919242161959604 : Int) * 7) * (240238067646110070130219827488835664709320792827 : Int) = (35347884064230760460336185526416299914922072865 : Int) * 7 * 240238067646110070130219827488835664709320792827 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH4)) = N3.frac (35347884064230760460336185526416299914922072865) (240238067646110070130219827488835664709320792827) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (240238067646110070130219827488835664709320792827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (240238067646110070130219827488835664709320792827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35347884064230760460336185526416299914922072865 : Int) * 240238067646110070130219827488835664709320792827 = (35347884064230760460336185526416299914922072865 : Int) * 240238067646110070130219827488835664709320792827 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH4)) = q11EdgeS003G038082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082E0LogY ^ 2) 3 2 q11EdgeS003G038082E0LogH4 q11EdgeS003G038082E0LogH3 q11EdgeS003G038082E0LogH4_exact hBridge32
theorem q11EdgeS003G038082E0LogH2_exact : hsum (q11EdgeS003G038082E0LogY ^ 2) 2 4 = q11EdgeS003G038082E0LogH2 := by
  have hBridge1 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt2 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge6 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge8 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E0LogH2 = N3.frac (209557669806191596462286779026391180897162934862078342586046815565310368) (1019749193782749216791406244386860353508845103590436514703107257425915215) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082E0LogH3 = N3.frac (35347884064230760460336185526416299914922072865) (240238067646110070130219827488835664709320792827) := rfl
  have hInt19 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (240238067646110070130219827488835664709320792827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203949838756549843358281248877372070701769020718087302940621451485183043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31729373330815186641241 : Int) * (35347884064230760460336185526416299914922072865 : Int) * (203949838756549843358281248877372070701769020718087302940621451485183043 : Int) = (1121566209928350620801106029803822039078782828798207929085072816025465 : Int) * 848948881228033782718809 * 240238067646110070130219827488835664709320792827 := rfl
  have hBridge23 : ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH3) = N3.frac (1121566209928350620801106029803822039078782828798207929085072816025465) (203949838756549843358281248877372070701769020718087302940621451485183043) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (203949838756549843358281248877372070701769020718087302940621451485183043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1019749193782749216791406244386860353508845103590436514703107257425915215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 203949838756549843358281248877372070701769020718087302940621451485183043 + (1121566209928350620801106029803822039078782828798207929085072816025465 : Int) * 5) * (1019749193782749216791406244386860353508845103590436514703107257425915215 : Int) = (209557669806191596462286779026391180897162934862078342586046815565310368 : Int) * 5 * 203949838756549843358281248877372070701769020718087302940621451485183043 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH3)) = N3.frac (209557669806191596462286779026391180897162934862078342586046815565310368) (1019749193782749216791406244386860353508845103590436514703107257425915215) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1019749193782749216791406244386860353508845103590436514703107257425915215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1019749193782749216791406244386860353508845103590436514703107257425915215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (209557669806191596462286779026391180897162934862078342586046815565310368 : Int) * 1019749193782749216791406244386860353508845103590436514703107257425915215 = (209557669806191596462286779026391180897162934862078342586046815565310368 : Int) * 1019749193782749216791406244386860353508845103590436514703107257425915215 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH3)) = q11EdgeS003G038082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082E0LogY ^ 2) 2 3 q11EdgeS003G038082E0LogH3 q11EdgeS003G038082E0LogH2 q11EdgeS003G038082E0LogH3_exact hBridge32
theorem q11EdgeS003G038082E0LogH1_exact : hsum (q11EdgeS003G038082E0LogY ^ 2) 1 5 = q11EdgeS003G038082E0LogH1 := by
  have hBridge1 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt2 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge6 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge8 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E0LogH1 = N3.frac (295220779271301140783131814352498751249681105600058225928180256422968014612814111561182906946333) (865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082E0LogH2 = N3.frac (209557669806191596462286779026391180897162934862078342586046815565310368) (1019749193782749216791406244386860353508845103590436514703107257425915215) := rfl
  have hInt19 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1019749193782749216791406244386860353508845103590436514703107257425915215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31729373330815186641241 : Int) * (209557669806191596462286779026391180897162934862078342586046815565310368 : Int) * (865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 : Int) = (6649133539616350522656204324197390918626291288930297685516452769602715301204354597563633686688 : Int) * 848948881228033782718809 * 1019749193782749216791406244386860353508845103590436514703107257425915215 := rfl
  have hBridge23 : ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH2) = N3.frac (6649133539616350522656204324197390918626291288930297685516452769602715301204354597563633686688) (865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 + (6649133539616350522656204324197390918626291288930297685516452769602715301204354597563633686688 : Int) * 3) * (865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 : Int) = (295220779271301140783131814352498751249681105600058225928180256422968014612814111561182906946333 : Int) * 3 * 865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH2)) = N3.frac (295220779271301140783131814352498751249681105600058225928180256422968014612814111561182906946333) (865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (295220779271301140783131814352498751249681105600058225928180256422968014612814111561182906946333 : Int) * 865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 = (295220779271301140783131814352498751249681105600058225928180256422968014612814111561182906946333 : Int) * 865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH2)) = q11EdgeS003G038082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082E0LogY ^ 2) 1 4 q11EdgeS003G038082E0LogH2 q11EdgeS003G038082E0LogH1 q11EdgeS003G038082E0LogH2_exact hBridge32
theorem q11EdgeS003G038082E0LogH0_exact : hsum (q11EdgeS003G038082E0LogY ^ 2) 0 6 = q11EdgeS003G038082E0LogH0 := by
  have hBridge1 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt2 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge6 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge8 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082E0LogH0 = N3.frac (744314897714652237980057411655764885183929939137168218625070584286312844750976741018917935429205545062271902405758007668) (734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082E0LogH1 = N3.frac (295220779271301140783131814352498751249681105600058225928180256422968014612814111561182906946333) (865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935) := rfl
  have hInt19 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31729373330815186641241 : Int) * (295220779271301140783131814352498751249681105600058225928180256422968014612814111561182906946333 : Int) * (734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 : Int) = (9367170320513299286241600516649538004890919657278275412059168024627908925223523760497635733597498192285331846111519253 : Int) * 848948881228033782718809 * 865714937195054370781426830084904080993164442933383784727991410960095897934829270890857819778935 := rfl
  have hBridge23 : ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH1) = N3.frac (9367170320513299286241600516649538004890919657278275412059168024627908925223523760497635733597498192285331846111519253) (734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 + (9367170320513299286241600516649538004890919657278275412059168024627908925223523760497635733597498192285331846111519253 : Int) * 1) * (734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 : Int) = (744314897714652237980057411655764885183929939137168218625070584286312844750976741018917935429205545062271902405758007668 : Int) * 1 * 734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH1)) = N3.frac (744314897714652237980057411655764885183929939137168218625070584286312844750976741018917935429205545062271902405758007668) (734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (744314897714652237980057411655764885183929939137168218625070584286312844750976741018917935429205545062271902405758007668 : Int) * 734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 = (744314897714652237980057411655764885183929939137168218625070584286312844750976741018917935429205545062271902405758007668 : Int) * 734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082E0LogY ^ 2) * q11EdgeS003G038082E0LogH1)) = q11EdgeS003G038082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082E0LogY ^ 2) 0 5 q11EdgeS003G038082E0LogH1 q11EdgeS003G038082E0LogH0 q11EdgeS003G038082E0LogH1_exact hBridge32
theorem q11EdgeS003G038082E0LogP0_exact : (q11EdgeS003G038082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082E0LogP0 := by
  have hBridge1 : q11EdgeS003G038082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082E0LogP1_exact : (q11EdgeS003G038082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082E0LogP1 := by
  have hBridge1 : q11EdgeS003G038082E0LogP1 = N3.frac (31729373330815186641241) (848948881228033782718809) := rfl
  have hBridge2 : q11EdgeS003G038082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt4 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge8 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge10 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31729373330815186641241 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 1 * 848948881228033782718809 := rfl
  have hBridge15 : (q11EdgeS003G038082E0LogP0 * (q11EdgeS003G038082E0LogY ^ 2)) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31729373330815186641241 : Int) * 848948881228033782718809 = (31729373330815186641241 : Int) * 848948881228033782718809 := rfl
  have hBridge19 : (q11EdgeS003G038082E0LogP0 * (q11EdgeS003G038082E0LogY ^ 2)) = q11EdgeS003G038082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E0LogY ^ 2) 0 q11EdgeS003G038082E0LogP0 q11EdgeS003G038082E0LogP1 q11EdgeS003G038082E0LogP0_exact hBridge19
theorem q11EdgeS003G038082E0LogP2_exact : (q11EdgeS003G038082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082E0LogP2 := by
  have hBridge1 : q11EdgeS003G038082E0LogP2 = N3.frac (1006753131966246011447793456265117782842020081) (720714202938330210390659482466506994127962378481) := rfl
  have hBridge2 : q11EdgeS003G038082E0LogP1 = N3.frac (31729373330815186641241) (848948881228033782718809) := rfl
  have hBridge3 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt4 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge8 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge10 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge9.trans hBridge8
  have hInt11 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (720714202938330210390659482466506994127962378481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31729373330815186641241 : Int) * (31729373330815186641241 : Int) * (720714202938330210390659482466506994127962378481 : Int) = (1006753131966246011447793456265117782842020081 : Int) * 848948881228033782718809 * 848948881228033782718809 := rfl
  have hBridge15 : (q11EdgeS003G038082E0LogP1 * (q11EdgeS003G038082E0LogY ^ 2)) = N3.frac (1006753131966246011447793456265117782842020081) (720714202938330210390659482466506994127962378481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (720714202938330210390659482466506994127962378481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (720714202938330210390659482466506994127962378481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006753131966246011447793456265117782842020081 : Int) * 720714202938330210390659482466506994127962378481 = (1006753131966246011447793456265117782842020081 : Int) * 720714202938330210390659482466506994127962378481 := rfl
  have hBridge19 : (q11EdgeS003G038082E0LogP1 * (q11EdgeS003G038082E0LogY ^ 2)) = q11EdgeS003G038082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E0LogY ^ 2) 1 q11EdgeS003G038082E0LogP1 q11EdgeS003G038082E0LogP2 q11EdgeS003G038082E0LogP1_exact hBridge19
theorem q11EdgeS003G038082E0LogP3_exact : (q11EdgeS003G038082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082E0LogP3 := by
  have hBridge1 : q11EdgeS003G038082E0LogP3 = N3.frac (31943645976124468360056913694822589171449783555230086899149864760521) (611849516269649530074843746632116212105307062154261908821864354455549129) := rfl
  have hBridge2 : q11EdgeS003G038082E0LogP2 = N3.frac (1006753131966246011447793456265117782842020081) (720714202938330210390659482466506994127962378481) := rfl
  have hBridge3 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt4 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge8 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge10 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge9.trans hBridge8
  have hInt11 : (720714202938330210390659482466506994127962378481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (611849516269649530074843746632116212105307062154261908821864354455549129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1006753131966246011447793456265117782842020081 : Int) * (31729373330815186641241 : Int) * (611849516269649530074843746632116212105307062154261908821864354455549129 : Int) = (31943645976124468360056913694822589171449783555230086899149864760521 : Int) * 720714202938330210390659482466506994127962378481 * 848948881228033782718809 := rfl
  have hBridge15 : (q11EdgeS003G038082E0LogP2 * (q11EdgeS003G038082E0LogY ^ 2)) = N3.frac (31943645976124468360056913694822589171449783555230086899149864760521) (611849516269649530074843746632116212105307062154261908821864354455549129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (611849516269649530074843746632116212105307062154261908821864354455549129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (611849516269649530074843746632116212105307062154261908821864354455549129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31943645976124468360056913694822589171449783555230086899149864760521 : Int) * 611849516269649530074843746632116212105307062154261908821864354455549129 = (31943645976124468360056913694822589171449783555230086899149864760521 : Int) * 611849516269649530074843746632116212105307062154261908821864354455549129 := rfl
  have hBridge19 : (q11EdgeS003G038082E0LogP2 * (q11EdgeS003G038082E0LogY ^ 2)) = q11EdgeS003G038082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E0LogY ^ 2) 2 q11EdgeS003G038082E0LogP2 q11EdgeS003G038082E0LogP3 q11EdgeS003G038082E0LogP2_exact hBridge19
theorem q11EdgeS003G038082E0LogP4_exact : (q11EdgeS003G038082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082E0LogP4 := by
  have hBridge1 : q11EdgeS003G038082E0LogP4 = N3.frac (1013551868723845556616287164911207190856628601529639467418352568963848389257358500807246561) (519428962317032622468856098050942448595898665760030270836794846576057538760897562534514691867361) := rfl
  have hBridge2 : q11EdgeS003G038082E0LogP3 = N3.frac (31943645976124468360056913694822589171449783555230086899149864760521) (611849516269649530074843746632116212105307062154261908821864354455549129) := rfl
  have hBridge3 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt4 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge8 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge10 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge9.trans hBridge8
  have hInt11 : (611849516269649530074843746632116212105307062154261908821864354455549129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (519428962317032622468856098050942448595898665760030270836794846576057538760897562534514691867361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31943645976124468360056913694822589171449783555230086899149864760521 : Int) * (31729373330815186641241 : Int) * (519428962317032622468856098050942448595898665760030270836794846576057538760897562534514691867361 : Int) = (1013551868723845556616287164911207190856628601529639467418352568963848389257358500807246561 : Int) * 611849516269649530074843746632116212105307062154261908821864354455549129 * 848948881228033782718809 := rfl
  have hBridge15 : (q11EdgeS003G038082E0LogP3 * (q11EdgeS003G038082E0LogY ^ 2)) = N3.frac (1013551868723845556616287164911207190856628601529639467418352568963848389257358500807246561) (519428962317032622468856098050942448595898665760030270836794846576057538760897562534514691867361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (519428962317032622468856098050942448595898665760030270836794846576057538760897562534514691867361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (519428962317032622468856098050942448595898665760030270836794846576057538760897562534514691867361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013551868723845556616287164911207190856628601529639467418352568963848389257358500807246561 : Int) * 519428962317032622468856098050942448595898665760030270836794846576057538760897562534514691867361 = (1013551868723845556616287164911207190856628601529639467418352568963848389257358500807246561 : Int) * 519428962317032622468856098050942448595898665760030270836794846576057538760897562534514691867361 := rfl
  have hBridge19 : (q11EdgeS003G038082E0LogP3 * (q11EdgeS003G038082E0LogY ^ 2)) = q11EdgeS003G038082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E0LogY ^ 2) 3 q11EdgeS003G038082E0LogP3 q11EdgeS003G038082E0LogP4 q11EdgeS003G038082E0LogP3_exact hBridge19
theorem q11EdgeS003G038082E0LogP5_exact : (q11EdgeS003G038082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082E0LogP5 := by
  have hBridge1 : q11EdgeS003G038082E0LogP5 = N3.frac (32159365632884280282728357630218222498670436663002801637281201706572955700361072709754486525944496641214938022201) (440968636436483363216289486683469208307423411687933965927806849757010961495451930355052179817364828121991942335787893049) := rfl
  have hBridge2 : q11EdgeS003G038082E0LogP4 = N3.frac (1013551868723845556616287164911207190856628601529639467418352568963848389257358500807246561) (519428962317032622468856098050942448595898665760030270836794846576057538760897562534514691867361) := rfl
  have hBridge3 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt4 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge8 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge10 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge9.trans hBridge8
  have hInt11 : (519428962317032622468856098050942448595898665760030270836794846576057538760897562534514691867361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (440968636436483363216289486683469208307423411687933965927806849757010961495451930355052179817364828121991942335787893049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1013551868723845556616287164911207190856628601529639467418352568963848389257358500807246561 : Int) * (31729373330815186641241 : Int) * (440968636436483363216289486683469208307423411687933965927806849757010961495451930355052179817364828121991942335787893049 : Int) = (32159365632884280282728357630218222498670436663002801637281201706572955700361072709754486525944496641214938022201 : Int) * 519428962317032622468856098050942448595898665760030270836794846576057538760897562534514691867361 * 848948881228033782718809 := rfl
  have hBridge15 : (q11EdgeS003G038082E0LogP4 * (q11EdgeS003G038082E0LogY ^ 2)) = N3.frac (32159365632884280282728357630218222498670436663002801637281201706572955700361072709754486525944496641214938022201) (440968636436483363216289486683469208307423411687933965927806849757010961495451930355052179817364828121991942335787893049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (440968636436483363216289486683469208307423411687933965927806849757010961495451930355052179817364828121991942335787893049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (440968636436483363216289486683469208307423411687933965927806849757010961495451930355052179817364828121991942335787893049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32159365632884280282728357630218222498670436663002801637281201706572955700361072709754486525944496641214938022201 : Int) * 440968636436483363216289486683469208307423411687933965927806849757010961495451930355052179817364828121991942335787893049 = (32159365632884280282728357630218222498670436663002801637281201706572955700361072709754486525944496641214938022201 : Int) * 440968636436483363216289486683469208307423411687933965927806849757010961495451930355052179817364828121991942335787893049 := rfl
  have hBridge19 : (q11EdgeS003G038082E0LogP4 * (q11EdgeS003G038082E0LogY ^ 2)) = q11EdgeS003G038082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E0LogY ^ 2) 4 q11EdgeS003G038082E0LogP4 q11EdgeS003G038082E0LogP5 q11EdgeS003G038082E0LogP4_exact hBridge19
theorem q11EdgeS003G038082E0LogP6_exact : (q11EdgeS003G038082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082E0LogP6 := by
  have hBridge1 : q11EdgeS003G038082E0LogP6 = N3.frac (1020396518247972939033758192929853042749481560599099663836726573214954664684517536797178063297356211116855118101367768475204016680191441) (374359830559404125004552049374557931075950959430019258973097053034118638696495907296463052452210113180604864289761632779192761449220340932658641) := rfl
  have hBridge2 : q11EdgeS003G038082E0LogP5 = N3.frac (32159365632884280282728357630218222498670436663002801637281201706572955700361072709754486525944496641214938022201) (440968636436483363216289486683469208307423411687933965927806849757010961495451930355052179817364828121991942335787893049) := rfl
  have hBridge3 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hInt4 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge8 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge10 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge9.trans hBridge8
  have hInt11 : (440968636436483363216289486683469208307423411687933965927806849757010961495451930355052179817364828121991942335787893049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (374359830559404125004552049374557931075950959430019258973097053034118638696495907296463052452210113180604864289761632779192761449220340932658641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32159365632884280282728357630218222498670436663002801637281201706572955700361072709754486525944496641214938022201 : Int) * (31729373330815186641241 : Int) * (374359830559404125004552049374557931075950959430019258973097053034118638696495907296463052452210113180604864289761632779192761449220340932658641 : Int) = (1020396518247972939033758192929853042749481560599099663836726573214954664684517536797178063297356211116855118101367768475204016680191441 : Int) * 440968636436483363216289486683469208307423411687933965927806849757010961495451930355052179817364828121991942335787893049 * 848948881228033782718809 := rfl
  have hBridge15 : (q11EdgeS003G038082E0LogP5 * (q11EdgeS003G038082E0LogY ^ 2)) = N3.frac (1020396518247972939033758192929853042749481560599099663836726573214954664684517536797178063297356211116855118101367768475204016680191441) (374359830559404125004552049374557931075950959430019258973097053034118638696495907296463052452210113180604864289761632779192761449220340932658641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (374359830559404125004552049374557931075950959430019258973097053034118638696495907296463052452210113180604864289761632779192761449220340932658641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (374359830559404125004552049374557931075950959430019258973097053034118638696495907296463052452210113180604864289761632779192761449220340932658641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1020396518247972939033758192929853042749481560599099663836726573214954664684517536797178063297356211116855118101367768475204016680191441 : Int) * 374359830559404125004552049374557931075950959430019258973097053034118638696495907296463052452210113180604864289761632779192761449220340932658641 = (1020396518247972939033758192929853042749481560599099663836726573214954664684517536797178063297356211116855118101367768475204016680191441 : Int) * 374359830559404125004552049374557931075950959430019258973097053034118638696495907296463052452210113180604864289761632779192761449220340932658641 := rfl
  have hBridge19 : (q11EdgeS003G038082E0LogP5 * (q11EdgeS003G038082E0LogY ^ 2)) = q11EdgeS003G038082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E0LogY ^ 2) 5 q11EdgeS003G038082E0LogP5 q11EdgeS003G038082E0LogP6 q11EdgeS003G038082E0LogP5_exact hBridge19
def q11EdgeS003G038082E0LogPositive : QI := ⟨((1855823656529 : Rat) / 1099511627776), ((1855823658939 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082E0LogPositive_exact : logPos q11EdgeS003G038082E0LogArgument q11EdgeS003G038082E0LogK = q11EdgeS003G038082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082E0LogArgument q11EdgeS003G038082E0LogK q11EdgeS003G038082E0LogDown q11EdgeS003G038082E0LogUp q11EdgeS003G038082E0LogY q11EdgeS003G038082E0LogH0 q11EdgeS003G038082E0LogP6 q11EdgeS003G038082E0LogPositive
    q11EdgeS003G038082E0LogDown_exact q11EdgeS003G038082E0LogUp_exact q11EdgeS003G038082E0LogY_exact q11EdgeS003G038082E0LogH0_exact q11EdgeS003G038082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082E0LogDown = N3.frac (371628406309) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G038082E0LogUp = N3.frac (743256812619) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082E0LogY = N3.frac (-178127407579) (921384220197) := rfl
  have hBridge7 : q11EdgeS003G038082E0LogH0 = N3.frac (744314897714652237980057411655764885183929939137168218625070584286312844750976741018917935429205545062271902405758007668) (734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415) := rfl
  have hBridge8 : q11EdgeS003G038082E0LogP6 = N3.frac (1020396518247972939033758192929853042749481560599099663836726573214954664684517536797178063297356211116855118101367768475204016680191441) (374359830559404125004552049374557931075950959430019258973097053034118638696495907296463052452210113180604864289761632779192761449220340932658641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (371628406309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371628406308 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (921384220197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921384220196 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-178127407579 : Int) * 1 < (0 : Int) * 921384220197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178127407578 rfl
  have hBridge16 : q11EdgeS003G038082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G038082E0LogY) = N3.frac (178127407579) (921384220197) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-178127407579) (921384220197))
  have hInt18 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-178127407579 : Int) * (744314897714652237980057411655764885183929939137168218625070584286312844750976741018917935429205545062271902405758007668 : Int) * (677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755 : Int) = (-132582883152339554834918190239826216948154026649667026866913326954811720928060184705825922833751300425474158095550167268320843315772 : Int) * 921384220197 * 734947727394138938693815811139115347179039019479889943213011416261684935825753217258420299695608046869986570559646488415 := rfl
  have hBridge22 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogH0) = N3.frac (-132582883152339554834918190239826216948154026649667026866913326954811720928060184705825922833751300425474158095550167268320843315772) (677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-132582883152339554834918190239826216948154026649667026866913326954811720928060184705825922833751300425474158095550167268320843315772 : Int) * (677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755 : Int) = (-265165766304679109669836380479652433896308053299334053733826653909623441856120369411651845667502600850948316191100334536641686631544 : Int) * 1 * 677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogH0)) = N3.frac (-265165766304679109669836380479652433896308053299334053733826653909623441856120369411651845667502600850948316191100334536641686631544) (677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (374359830559404125004552049374557931075950959430019258973097053034118638696495907296463052452210113180604864289761632779192761449220340932658641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (344929240553057620002304299088275300896016747934642278521618823211840154750554070100753612079901923742108724308407034269265996395036927443868161627778772277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178127407579 : Int) * (1020396518247972939033758192929853042749481560599099663836726573214954664684517536797178063297356211116855118101367768475204016680191441 : Int) * (344929240553057620002304299088275300896016747934642278521618823211840154750554070100753612079901923742108724308407034269265996395036927443868161627778772277 : Int) = (181760586498149186701828764072146449102410212735780813240686481216240213934266332728044067138006030490759222418734517132556373234370375306754331339 : Int) * 921384220197 * 374359830559404125004552049374557931075950959430019258973097053034118638696495907296463052452210113180604864289761632779192761449220340932658641 := rfl
  have hBridge32 : ((-q11EdgeS003G038082E0LogY) * q11EdgeS003G038082E0LogP6) = N3.frac (181760586498149186701828764072146449102410212735780813240686481216240213934266332728044067138006030490759222418734517132556373234370375306754331339) (344929240553057620002304299088275300896016747934642278521618823211840154750554070100753612079901923742108724308407034269265996395036927443868161627778772277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (921384220197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-178127407579 : Int) * (-178127407579 : Int) * (848948881228033782718809 : Int) = (31729373330815186641241 : Int) * 921384220197 * 921384220197 := rfl
  have hBridge37 : (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) = N3.frac (31729373330815186641241) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G038082E0LogY ^ 2) = (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogY) := pow_two q11EdgeS003G038082E0LogY
  have hBridge39 : (q11EdgeS003G038082E0LogY ^ 2) = N3.frac (31729373330815186641241) (848948881228033782718809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 848948881228033782718809 - (31729373330815186641241 : Int) * 1) * (848948881228033782718809 : Int) = (817219507897218596077568 : Int) * 1 * 848948881228033782718809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G038082E0LogY ^ 2)) = N3.frac (817219507897218596077568) (848948881228033782718809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (344929240553057620002304299088275300896016747934642278521618823211840154750554070100753612079901923742108724308407034269265996395036927443868161627778772277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (848948881228033782718809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (332037547203522736750622043837334104395656398871415692384209719104887912022666555585594649916010797259619166251894736990098780541839679603874289947879931904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (817219507897218596077568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (181760586498149186701828764072146449102410212735780813240686481216240213934266332728044067138006030490759222418734517132556373234370375306754331339 : Int) * 848948881228033782718809 * (332037547203522736750622043837334104395656398871415692384209719104887912022666555585594649916010797259619166251894736990098780541839679603874289947879931904 : Int) = (181760586498149186701828764072146449102410212735780813240686481216240213934266332728044067138006030490759222418734517132556373234370375306754331339 : Int) * 344929240553057620002304299088275300896016747934642278521618823211840154750554070100753612079901923742108724308407034269265996395036927443868161627778772277 * (817219507897218596077568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G038082E0LogY) * q11EdgeS003G038082E0LogP6) / ((1 : Rat) - (q11EdgeS003G038082E0LogY ^ 2))) = N3.frac (181760586498149186701828764072146449102410212735780813240686481216240213934266332728044067138006030490759222418734517132556373234370375306754331339) (332037547203522736750622043837334104395656398871415692384209719104887912022666555585594649916010797259619166251894736990098780541839679603874289947879931904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (332037547203522736750622043837334104395656398871415692384209719104887912022666555585594649916010797259619166251894736990098780541839679603874289947879931904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (166018773601761368375311021918667052197828199435707846192104859552443956011333277792797324958005398629809583125947368495049390270919839801937144973939965952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (181760586498149186701828764072146449102410212735780813240686481216240213934266332728044067138006030490759222418734517132556373234370375306754331339 : Int) * (166018773601761368375311021918667052197828199435707846192104859552443956011333277792797324958005398629809583125947368495049390270919839801937144973939965952 : Int) = (181760586498149186701828764072146449102410212735780813240686481216240213934266332728044067138006030490759222418734517132556373234370375306754331339 : Int) * 1 * 332037547203522736750622043837334104395656398871415692384209719104887912022666555585594649916010797259619166251894736990098780541839679603874289947879931904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G038082E0LogY) * q11EdgeS003G038082E0LogP6) / ((1 : Rat) - (q11EdgeS003G038082E0LogY ^ 2)))) = N3.frac (181760586498149186701828764072146449102410212735780813240686481216240213934266332728044067138006030490759222418734517132556373234370375306754331339) (166018773601761368375311021918667052197828199435707846192104859552443956011333277792797324958005398629809583125947368495049390270919839801937144973939965952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G038082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G038082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G038082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G038082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((743256812619 : Int) * 549755813888 - (371628406309 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G038082E0LogUp - q11EdgeS003G038082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (743256812618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (371628406309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (743256812618 : Int) = (1 : Int) * 1099511627776 * (371628406309 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G038082E0LogUp - q11EdgeS003G038082E0LogDown) / q11EdgeS003G038082E0LogDown) = N3.frac (1) (743256812618) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (166018773601761368375311021918667052197828199435707846192104859552443956011333277792797324958005398629809583125947368495049390270919839801937144973939965952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-265165766304679109669836380479652433896308053299334053733826653909623441856120369411651845667502600850948316191100334536641686631544 : Int) * 166018773601761368375311021918667052197828199435707846192104859552443956011333277792797324958005398629809583125947368495049390270919839801937144973939965952 - (181760586498149186701828764072146449102410212735780813240686481216240213934266332728044067138006030490759222418734517132556373234370375306754331339 : Int) * 677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755) * (830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760 : Int) = (-325047956484851028044694878702345753734686827672379313645693792957218421657447431428150100180903917510667362703912454756550877797411036741010025545061064183 : Int) * 677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755 * 166018773601761368375311021918667052197828199435707846192104859552443956011333277792797324958005398629809583125947368495049390270919839801937144973939965952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082E0LogY) * q11EdgeS003G038082E0LogP6) / ((1 : Rat) - (q11EdgeS003G038082E0LogY ^ 2))))) = N3.frac (-325047956484851028044694878702345753734686827672379313645693792957218421657447431428150100180903917510667362703912454756550877797411036741010025545061064183) (830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G038082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (79163920212631878078132163009007955645479297368863986106922559524747827535311354538344061354639720263390342295621570823216147551975173855751583563776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-325047956484851028044694878702345753734686827672379313645693792957218421657447431428150100180903917510667362703912454756550877797411036741010025545061064183 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760) * (79163920212631878078132163009007955645479297368863986106922559524747827535311354538344061354639720263390342295621570823216147551975173855751583563776000000000000000000000 : Int) = (133617755522380877312818763976283152236056501774257752910595488834921116225346240808021973829061764128538296366773120661131837330433085894553024332094225762095283503401401 : Int) * 830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082E0LogY) * q11EdgeS003G038082E0LogP6) / ((1 : Rat) - (q11EdgeS003G038082E0LogY ^ 2))))) + ((q11EdgeS003G038082E0LogK : Rat) * L2.lo)) = N3.frac (133617755522380877312818763976283152236056501774257752910595488834921116225346240808021973829061764128538296366773120661131837330433085894553024332094225762095283503401401) (79163920212631878078132163009007955645479297368863986106922559524747827535311354538344061354639720263390342295621570823216147551975173855751583563776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (166018773601761368375311021918667052197828199435707846192104859552443956011333277792797324958005398629809583125947368495049390270919839801937144973939965952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-265165766304679109669836380479652433896308053299334053733826653909623441856120369411651845667502600850948316191100334536641686631544 : Int) * 166018773601761368375311021918667052197828199435707846192104859552443956011333277792797324958005398629809583125947368495049390270919839801937144973939965952 + (181760586498149186701828764072146449102410212735780813240686481216240213934266332728044067138006030490759222418734517132556373234370375306754331339 : Int) * 677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755) * (830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760 : Int) = (-325047954667245163063203011684058113013222336648277186287885660550353609495045292085486772900463246130607057796320230569205706471847304397306272477517750793 : Int) * 677169238690606040896674670892762820444993790707313887850703136436331139485113616353813510067112856731060802958962197604244169517755 * 166018773601761368375311021918667052197828199435707846192104859552443956011333277792797324958005398629809583125947368495049390270919839801937144973939965952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082E0LogY) * q11EdgeS003G038082E0LogP6) / ((1 : Rat) - (q11EdgeS003G038082E0LogY ^ 2))))) = N3.frac (-325047954667245163063203011684058113013222336648277186287885660550353609495045292085486772900463246130607057796320230569205706471847304397306272477517750793) (830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (743256812618 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-325047954667245163063203011684058113013222336648277186287885660550353609495045292085486772900463246130607057796320230569205706471847304397306272477517750793 : Int) * 743256812618 + (1 : Int) * 830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760) * (830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760 : Int) = (-325047954666128329885334197293758750622194120544509134384649443517524662921631403485045821632207020931008510666156631356624749287024065385897336356043006473 : Int) * 830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760 * 743256812618 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082E0LogY) * q11EdgeS003G038082E0LogP6) / ((1 : Rat) - (q11EdgeS003G038082E0LogY ^ 2))))) + ((q11EdgeS003G038082E0LogUp - q11EdgeS003G038082E0LogDown) / q11EdgeS003G038082E0LogDown)) = N3.frac (-325047954666128329885334197293758750622194120544509134384649443517524662921631403485045821632207020931008510666156631356624749287024065385897336356043006473) (830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G038082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (79163920212631878078132163009007955645479297368863986106922559524747827535311354538344061354639720263390342295621570823216147551975173855751583563776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-325047954666128329885334197293758750622194120544509134384649443517524662921631403485045821632207020931008510666156631356624749287024065385897336356043006473 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760) * (79163920212631878078132163009007955645479297368863986106922559524747827535311354538344061354639720263390342295621570823216147551975173855751583563776000000000000000000000 : Int) = (133617755695827789903022141033607888224494380617245784778959038299264127740839404950286429423016508061887029497430879791549973188709088957997012182577343371789674484561479 : Int) * 830093868008806841876555109593335260989140997178539230960524297762219780056666388963986624790026993149047915629736842475246951354599199009685724869699829760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082E0LogY) * q11EdgeS003G038082E0LogP6) / ((1 : Rat) - (q11EdgeS003G038082E0LogY ^ 2))))) + ((q11EdgeS003G038082E0LogUp - q11EdgeS003G038082E0LogDown) / q11EdgeS003G038082E0LogDown)) + ((q11EdgeS003G038082E0LogK : Rat) * L2.hi)) = N3.frac (133617755695827789903022141033607888224494380617245784778959038299264127740839404950286429423016508061887029497430879791549973188709088957997012182577343371789674484561479) (79163920212631878078132163009007955645479297368863986106922559524747827535311354538344061354639720263390342295621570823216147551975173855751583563776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (79163920212631878078132163009007955645479297368863986106922559524747827535311354538344061354639720263390342295621570823216147551975173855751583563776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1855823656529 : Int) * 79163920212631878078132163009007955645479297368863986106922559524747827535311354538344061354639720263390342295621570823216147551975173855751583563776000000000000000000000 ≤ (133617755522380877312818763976283152236056501774257752910595488834921116225346240808021973829061764128538296366773120661131837330433085894553024332094225762095283503401401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12108463684560020542419562506460413067482425105567749709380490254742216189143283728365173184548320299273186616592164098765433755433468515784176398315285237074446228914176 rfl
  have hInt115 : (133617755522380877312818763976283152236056501774257752910595488834921116225346240808021973829061764128538296366773120661131837330433085894553024332094225762095283503401401 : Int) * 1099511627776 < ((1855823656529 : Int)+1) * 79163920212631878078132163009007955645479297368863986106922559524747827535311354538344061354639720263390342295621570823216147551975173855751583563776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67055456528071857535712600502547542577996872263296236397542069270005611346168070809978888170091399964117155679029406724450713796541705339967407165460714762925553771085823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082E0LogY) * q11EdgeS003G038082E0LogP6) / ((1 : Rat) - (q11EdgeS003G038082E0LogY ^ 2))))) + ((q11EdgeS003G038082E0LogK : Rat) * L2.lo))) = N3.frac (1855823656529) 1099511627776 := root129_rdn_cert (1855823656529 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (79163920212631878078132163009007955645479297368863986106922559524747827535311354538344061354639720263390342295621570823216147551975173855751583563776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1855823658939 : Int)-1) * 79163920212631878078132163009007955645479297368863986106922559524747827535311354538344061354639720263390342295621570823216147551975173855751583563776000000000000000000000 < (133617755695827789903022141033607888224494380617245784778959038299264127740839404950286429423016508061887029497430879791549973188709088957997012182577343371789674484561479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13121866230469269513452204283075745218297506783194047017812056947027233086036609633170777290988620948871827514798884015628950413701332095679322304261350829365556836040703 rfl
  have hInt119 : (133617755695827789903022141033607888224494380617245784778959038299264127740839404950286429423016508061887029497430879791549973188709088957997012182577343371789674484561479 : Int) * 1099511627776 ≤ (1855823658939 : Int) * 79163920212631878078132163009007955645479297368863986106922559524747827535311354538344061354639720263390342295621570823216147551975173855751583563776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66042053982162608564679958725932210427181790585669939089110502577720594449274744905173284063651099314518514780822686807587197138273841760072261259514649170634443163959296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082E0LogY) * q11EdgeS003G038082E0LogP6) / ((1 : Rat) - (q11EdgeS003G038082E0LogY ^ 2))))) + ((q11EdgeS003G038082E0LogUp - q11EdgeS003G038082E0LogDown) / q11EdgeS003G038082E0LogDown)) + ((q11EdgeS003G038082E0LogK : Rat) * L2.hi))) = N3.frac (1855823658939) 1099511627776 := root129_rup_cert (1855823658939 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G038082E0LogPositive.lo = N3.frac (1855823656529) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G038082E0LogPositive.hi = N3.frac (1855823658939) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1855823656529 : Int) * 1099511627776 = (1855823656529 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082E0LogY) * q11EdgeS003G038082E0LogP6) / ((1 : Rat) - (q11EdgeS003G038082E0LogY ^ 2))))) + ((q11EdgeS003G038082E0LogK : Rat) * L2.lo))) = q11EdgeS003G038082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1855823658939 : Int) * 1099511627776 = (1855823658939 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G038082E0LogY * q11EdgeS003G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082E0LogY) * q11EdgeS003G038082E0LogP6) / ((1 : Rat) - (q11EdgeS003G038082E0LogY ^ 2))))) + ((q11EdgeS003G038082E0LogUp - q11EdgeS003G038082E0LogDown) / q11EdgeS003G038082E0LogDown)) + ((q11EdgeS003G038082E0LogK : Rat) * L2.hi))) = q11EdgeS003G038082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G038082E0LogValue : QI := ⟨((1855823656529 : Rat) / 1099511627776), ((1855823658939 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082E0LogValue_exact : logI q11EdgeS003G038082E0LogArgument = q11EdgeS003G038082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082E0LogArgument q11EdgeS003G038082E0LogK q11EdgeS003G038082E0LogPositive q11EdgeS003G038082E0LogValue q11EdgeS003G038082E0LogK_exact q11EdgeS003G038082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082E0LogArgument = N3.frac (151321018218816358930331304923968319117698961) (27981448712248741942157856278992374025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt7 : (0 : Int) * 27981448712248741942157856278992374025000000 < (151321018218816358930331304923968319117698961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151321018218816358930331304923968319117698960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082E0LogPositive.lo = N3.frac (1855823656529) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G038082E0LogPositive.hi = N3.frac (1855823658939) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G038082E0LogValue.lo = N3.frac (1855823656529) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G038082E0LogValue.hi = N3.frac (1855823658939) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1855823656529 : Int) * 1099511627776 = (1855823656529 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G038082E0LogPositive.lo = q11EdgeS003G038082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1855823658939 : Int) * 1099511627776 = (1855823658939 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G038082E0LogPositive.hi = q11EdgeS003G038082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082E0AtanMagnitude : Rat := ((11988479640156226010281 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082E0AtanReduced : Rat := ((2756333458850000000000 : Rat) / 11988479640156226010281)
def q11EdgeS003G038082E0AtanRatio : Rat := ((-963145804756226010281 : Rat) / 50710252019474904041124)
def q11EdgeS003G038082E0AtanDown : Rat := ((-20883154183 : Rat) / 1099511627776)
def q11EdgeS003G038082E0AtanUp : Rat := ((-10441577091 : Rat) / 549755813888)
def q11EdgeS003G038082E0AtanIndex : Nat := 1
theorem q11EdgeS003G038082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082E0AtanArgument = q11EdgeS003G038082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082E0AtanArgument = N3.frac (11988479640156226010281) (2756333458850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (0 : Int) * 2756333458850000000000 ≤ (11988479640156226010281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11988479640156226010281 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082E0AtanMagnitude = N3.frac (11988479640156226010281) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11988479640156226010281 : Int) * 2756333458850000000000 = (11988479640156226010281 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082E0AtanArgument = q11EdgeS003G038082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082E0AtanMagnitude = q11EdgeS003G038082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G038082E0AtanMagnitude = N3.frac (11988479640156226010281) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (1 : Int) * 2756333458850000000000 < (11988479640156226010281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9232146181306226010280 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11988479640156226010281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11988479640156226010281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2756333458850000000000 * (11988479640156226010281 : Int) = (2756333458850000000000 : Int) * 1 * (11988479640156226010281 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082E0AtanMagnitude) = N3.frac (2756333458850000000000) (11988479640156226010281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082E0AtanReduced = N3.frac (2756333458850000000000) (11988479640156226010281) := rfl
  have hInt14 : (11988479640156226010281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11988479640156226010281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2756333458850000000000 : Int) * 11988479640156226010281 = (2756333458850000000000 : Int) * 11988479640156226010281 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082E0AtanMagnitude) = q11EdgeS003G038082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082E0AtanIndex_exact : atIdx q11EdgeS003G038082E0AtanReduced = q11EdgeS003G038082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G038082E0AtanReduced = N3.frac (2756333458850000000000) (11988479640156226010281) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11988479640156226010281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11988479640156226010280 rfl
  have hInt12 : (1 : Int) * 11988479640156226010281 ≤ (2756333458850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10062188030643773989719 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11988479640156226010281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11988479640156226010280 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2756333458850000000000 : Int) * 8 < (3 : Int) * 11988479640156226010281 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13914771249668678030842 rfl
  have hBridge25 : q11EdgeS003G038082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G038082E0AtanIndex]
theorem q11EdgeS003G038082E0AtanRatio_exact : (q11EdgeS003G038082E0AtanReduced - (q11EdgeS003G038082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082E0AtanReduced * ((q11EdgeS003G038082E0AtanIndex : Rat) / 4)) = q11EdgeS003G038082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G038082E0AtanReduced = N3.frac (2756333458850000000000) (11988479640156226010281) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G038082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G038082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11988479640156226010281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47953918560624904041124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2756333458850000000000 : Int) * 4 - (1 : Int) * 11988479640156226010281) * (47953918560624904041124 : Int) = (-963145804756226010281 : Int) * 11988479640156226010281 * 4 := rfl
  have hBridge16 : (q11EdgeS003G038082E0AtanReduced - ((q11EdgeS003G038082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-963145804756226010281) (47953918560624904041124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11988479640156226010281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11988479640156226010281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756333458850000000000 : Int) * (1 : Int) * (11988479640156226010281 : Int) = (689083364712500000000 : Int) * 11988479640156226010281 * 4 := rfl
  have hBridge22 : (q11EdgeS003G038082E0AtanReduced * ((q11EdgeS003G038082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (689083364712500000000) (11988479640156226010281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11988479640156226010281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11988479640156226010281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11988479640156226010281 + (689083364712500000000 : Int) * 1) * (11988479640156226010281 : Int) = (12677563004868726010281 : Int) * 1 * 11988479640156226010281 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082E0AtanReduced * ((q11EdgeS003G038082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12677563004868726010281) (11988479640156226010281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47953918560624904041124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11988479640156226010281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50710252019474904041124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12677563004868726010281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-963145804756226010281 : Int) * 11988479640156226010281 * (50710252019474904041124 : Int) = (-963145804756226010281 : Int) * 47953918560624904041124 * (12677563004868726010281 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082E0AtanReduced - ((q11EdgeS003G038082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082E0AtanReduced * ((q11EdgeS003G038082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-963145804756226010281) (50710252019474904041124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082E0AtanRatio = N3.frac (-963145804756226010281) (50710252019474904041124) := rfl
  have hInt35 : (50710252019474904041124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (50710252019474904041124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-963145804756226010281 : Int) * 50710252019474904041124 = (-963145804756226010281 : Int) * 50710252019474904041124 := rfl
  have hBridge38 : ((q11EdgeS003G038082E0AtanReduced - ((q11EdgeS003G038082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082E0AtanReduced * ((q11EdgeS003G038082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082E0AtanDown_exact : rdn q11EdgeS003G038082E0AtanRatio = q11EdgeS003G038082E0AtanDown := by
  have hBridge1 : q11EdgeS003G038082E0AtanRatio = N3.frac (-963145804756226010281) (50710252019474904041124) := rfl
  have hInt2 : 0 < (50710252019474904041124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-20883154183 : Int) * 50710252019474904041124 ≤ (-963145804756226010281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8337996355309843456636 rfl
  have hInt4 : (-963145804756226010281 : Int) * 1099511627776 < ((-20883154183 : Int)+1) * 50710252019474904041124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42372255664165060584487 rfl
  have hBridge5 : (rdn q11EdgeS003G038082E0AtanRatio) = N3.frac (-20883154183) 1099511627776 := root129_rdn_cert (-20883154183 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20883154183 : Int) * 1099511627776 = (-20883154183 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082E0AtanRatio) = q11EdgeS003G038082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082E0AtanUp_exact : rup q11EdgeS003G038082E0AtanRatio = q11EdgeS003G038082E0AtanUp := by
  have hBridge1 : q11EdgeS003G038082E0AtanRatio = N3.frac (-963145804756226010281) (50710252019474904041124) := rfl
  have hInt2 : 0 < (50710252019474904041124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-20883154182 : Int)-1) * 50710252019474904041124 < (-963145804756226010281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8337996355309843456635 rfl
  have hInt4 : (-963145804756226010281 : Int) * 1099511627776 ≤ (-20883154182 : Int) * 50710252019474904041124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42372255664165060584488 rfl
  have hBridge5 : (rup q11EdgeS003G038082E0AtanRatio) = N3.frac (-20883154182) 1099511627776 := root129_rup_cert (-20883154182 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082E0AtanUp = N3.frac (-10441577091) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20883154182 : Int) * 549755813888 = (-10441577091 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082E0AtanRatio) = q11EdgeS003G038082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082E0AtanH0 : Rat := ((8946420158204993198623440851871112543219847451693688021217837820444183785018295795033338852358203636163050678294925528338293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G038082E0AtanH1 : Rat := ((2466531184787216984161640703385672932703042812126495803071708024390431920047797245123199960594425723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G038082E0AtanH2 : Rat := ((1224109606324560892042274253441130975991878013863543481879782326135484849813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G038082E0AtanH3 : Rat := ((144648078140795832594280473078230005419701758788319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G038082E0AtanH4 : Rat := ((13294259060603242368190535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G038082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082E0AtanP1 : Rat := ((436106128630950397489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G038082E0AtanP2 : Rat := ((190188555429475054016075829275527097505121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G038082E0AtanP3 : Rat := ((82942394618261287525627674097791957929395904552334555163041169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G038082E0AtanP4 : Rat := ((36171686616350505048177639502789642368348130626156107587700485100214454782621224641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G038082E0AtanP5 : Rat := ((15774694216308580295839096426435018871131926180072563974526769523400887846338456213042978824566911326449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G038082E0AtanP6 : Rat := ((6879440825011378992042810937492164026542049907543181524638149719789813491889804390310474693613956131098120079172012788886561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G038082E0AtanH6_exact : hsum (-q11EdgeS003G038082E0AtanDown ^ 2) 6 0 = q11EdgeS003G038082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge8 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (-436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082E0AtanH5_exact : hsum (-q11EdgeS003G038082E0AtanDown ^ 2) 5 1 = q11EdgeS003G038082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge8 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (-436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-436106128630950397489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH6)) = q11EdgeS003G038082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082E0AtanDown ^ 2) 5 0 q11EdgeS003G038082E0AtanH6 q11EdgeS003G038082E0AtanH5 q11EdgeS003G038082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fab54550c6d9245e : q11EdgeS003G038082E0AtanH4 = N3.frac (13294259060603242368190535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanH4_exact : hsum (-q11EdgeS003G038082E0AtanDown ^ 2) 4 2 = q11EdgeS003G038082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge8 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (-436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E0AtanH4 = N3.frac (13294259060603242368190535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fab54550c6d9245e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-436106128630950397489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-436106128630950397489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH5) = N3.frac (-436106128630950397489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-436106128630950397489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294259060603242368190535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH5)) = N3.frac (13294259060603242368190535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294259060603242368190535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294259060603242368190535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH5)) = q11EdgeS003G038082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082E0AtanDown ^ 2) 4 1 q11EdgeS003G038082E0AtanH5 q11EdgeS003G038082E0AtanH4 q11EdgeS003G038082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2c44bc1bd6c83f1d : q11EdgeS003G038082E0AtanH3 = N3.frac (144648078140795832594280473078230005419701758788319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanH3_exact : hsum (-q11EdgeS003G038082E0AtanDown ^ 2) 3 3 = q11EdgeS003G038082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge8 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (-436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E0AtanH3 = N3.frac (144648078140795832594280473078230005419701758788319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c44bc1bd6c83f1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082E0AtanH4 = N3.frac (13294259060603242368190535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fab54550c6d9245e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-436106128630950397489 : Int) * (13294259060603242368190535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5797707851936615412046480097430503747937566615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH4) = N3.frac (-5797707851936615412046480097430503747937566615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5797707851936615412046480097430503747937566615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144648078140795832594280473078230005419701758788319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH4)) = N3.frac (144648078140795832594280473078230005419701758788319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144648078140795832594280473078230005419701758788319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144648078140795832594280473078230005419701758788319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH4)) = q11EdgeS003G038082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082E0AtanDown ^ 2) 3 2 q11EdgeS003G038082E0AtanH4 q11EdgeS003G038082E0AtanH3 q11EdgeS003G038082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_44c627cdbe57f209 : q11EdgeS003G038082E0AtanH2 = N3.frac (1224109606324560892042274253441130975991878013863543481879782326135484849813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanH2_exact : hsum (-q11EdgeS003G038082E0AtanDown ^ 2) 2 4 = q11EdgeS003G038082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge8 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (-436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E0AtanH2 = N3.frac (1224109606324560892042274253441130975991878013863543481879782326135484849813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44c627cdbe57f209
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082E0AtanH3 = N3.frac (144648078140795832594280473078230005419701758788319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c44bc1bd6c83f1d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-436106128630950397489 : Int) * (144648078140795832594280473078230005419701758788319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-63081913371889671790182914742311095313665334252091219698154272060130991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH3) = N3.frac (-63081913371889671790182914742311095313665334252091219698154272060130991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-63081913371889671790182914742311095313665334252091219698154272060130991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224109606324560892042274253441130975991878013863543481879782326135484849813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH3)) = N3.frac (1224109606324560892042274253441130975991878013863543481879782326135484849813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224109606324560892042274253441130975991878013863543481879782326135484849813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224109606324560892042274253441130975991878013863543481879782326135484849813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH3)) = q11EdgeS003G038082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082E0AtanDown ^ 2) 2 3 q11EdgeS003G038082E0AtanH3 q11EdgeS003G038082E0AtanH2 q11EdgeS003G038082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_12c08f3b23b7dab2 : q11EdgeS003G038082E0AtanH1 = N3.frac (2466531184787216984161640703385672932703042812126495803071708024390431920047797245123199960594425723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanH1_exact : hsum (-q11EdgeS003G038082E0AtanDown ^ 2) 1 5 = q11EdgeS003G038082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge8 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (-436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E0AtanH1 = N3.frac (2466531184787216984161640703385672932703042812126495803071708024390431920047797245123199960594425723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12c08f3b23b7dab2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082E0AtanH2 = N3.frac (1224109606324560892042274253441130975991878013863543481879782326135484849813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44c627cdbe57f209
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-436106128630950397489 : Int) * (1224109606324560892042274253441130975991878013863543481879782326135484849813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-533841701434161004609367240159759663080911195438146217125032644231863228842590153321249817319557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH2) = N3.frac (-533841701434161004609367240159759663080911195438146217125032644231863228842590153321249817319557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-533841701434161004609367240159759663080911195438146217125032644231863228842590153321249817319557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466531184787216984161640703385672932703042812126495803071708024390431920047797245123199960594425723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH2)) = N3.frac (2466531184787216984161640703385672932703042812126495803071708024390431920047797245123199960594425723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466531184787216984161640703385672932703042812126495803071708024390431920047797245123199960594425723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466531184787216984161640703385672932703042812126495803071708024390431920047797245123199960594425723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH2)) = q11EdgeS003G038082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082E0AtanDown ^ 2) 1 4 q11EdgeS003G038082E0AtanH2 q11EdgeS003G038082E0AtanH1 q11EdgeS003G038082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_39d518fd465dd352 : q11EdgeS003G038082E0AtanH0 = N3.frac (8946420158204993198623440851871112543219847451693688021217837820444183785018295795033338852358203636163050678294925528338293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanH0_exact : hsum (-q11EdgeS003G038082E0AtanDown ^ 2) 0 6 = q11EdgeS003G038082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge8 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (-436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082E0AtanH0 = N3.frac (8946420158204993198623440851871112543219847451693688021217837820444183785018295795033338852358203636163050678294925528338293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39d518fd465dd352
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082E0AtanH1 = N3.frac (2466531184787216984161640703385672932703042812126495803071708024390431920047797245123199960594425723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12c08f3b23b7dab2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-436106128630950397489 : Int) * (2466531184787216984161640703385672932703042812126495803071708024390431920047797245123199960594425723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1075669366145064534319079119323601332583120459571450740396849969160225270058944358382296757473949762353812590644536209547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH1) = N3.frac (-1075669366145064534319079119323601332583120459571450740396849969160225270058944358382296757473949762353812590644536209547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1075669366145064534319079119323601332583120459571450740396849969160225270058944358382296757473949762353812590644536209547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946420158204993198623440851871112543219847451693688021217837820444183785018295795033338852358203636163050678294925528338293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH1)) = N3.frac (8946420158204993198623440851871112543219847451693688021217837820444183785018295795033338852358203636163050678294925528338293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946420158204993198623440851871112543219847451693688021217837820444183785018295795033338852358203636163050678294925528338293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946420158204993198623440851871112543219847451693688021217837820444183785018295795033338852358203636163050678294925528338293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082E0AtanDown ^ 2)) * q11EdgeS003G038082E0AtanH1)) = q11EdgeS003G038082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082E0AtanDown ^ 2) 0 5 q11EdgeS003G038082E0AtanH1 q11EdgeS003G038082E0AtanH0 q11EdgeS003G038082E0AtanH1_exact hBridge33
theorem q11EdgeS003G038082E0AtanP0_exact : (q11EdgeS003G038082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G038082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_48e1515d82086eb6 : q11EdgeS003G038082E0AtanP1 = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanP1_exact : (q11EdgeS003G038082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G038082E0AtanP1 = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48e1515d82086eb6
  have hBridge2 : q11EdgeS003G038082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge10 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (436106128630950397489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E0AtanP0 * (q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (436106128630950397489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (436106128630950397489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082E0AtanP0 * (q11EdgeS003G038082E0AtanDown ^ 2)) = q11EdgeS003G038082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E0AtanDown ^ 2) 0 q11EdgeS003G038082E0AtanP0 q11EdgeS003G038082E0AtanP1 q11EdgeS003G038082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ea4c292800944169 : q11EdgeS003G038082E0AtanP2 = N3.frac (190188555429475054016075829275527097505121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanP2_exact : (q11EdgeS003G038082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G038082E0AtanP2 = N3.frac (190188555429475054016075829275527097505121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea4c292800944169
  have hBridge2 : q11EdgeS003G038082E0AtanP1 = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48e1515d82086eb6
  have hBridge3 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge10 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (436106128630950397489 : Int) * (436106128630950397489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (190188555429475054016075829275527097505121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E0AtanP1 * (q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (190188555429475054016075829275527097505121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (190188555429475054016075829275527097505121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (190188555429475054016075829275527097505121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082E0AtanP1 * (q11EdgeS003G038082E0AtanDown ^ 2)) = q11EdgeS003G038082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E0AtanDown ^ 2) 1 q11EdgeS003G038082E0AtanP1 q11EdgeS003G038082E0AtanP2 q11EdgeS003G038082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3f5f8f944faede8c : q11EdgeS003G038082E0AtanP3 = N3.frac (82942394618261287525627674097791957929395904552334555163041169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanP3_exact : (q11EdgeS003G038082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G038082E0AtanP3 = N3.frac (82942394618261287525627674097791957929395904552334555163041169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f5f8f944faede8c
  have hBridge2 : q11EdgeS003G038082E0AtanP2 = N3.frac (190188555429475054016075829275527097505121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea4c292800944169
  have hBridge3 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge10 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (190188555429475054016075829275527097505121 : Int) * (436106128630950397489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (82942394618261287525627674097791957929395904552334555163041169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E0AtanP2 * (q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (82942394618261287525627674097791957929395904552334555163041169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82942394618261287525627674097791957929395904552334555163041169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (82942394618261287525627674097791957929395904552334555163041169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082E0AtanP2 * (q11EdgeS003G038082E0AtanDown ^ 2)) = q11EdgeS003G038082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E0AtanDown ^ 2) 2 q11EdgeS003G038082E0AtanP2 q11EdgeS003G038082E0AtanP3 q11EdgeS003G038082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6176fb12ce8a73dc : q11EdgeS003G038082E0AtanP4 = N3.frac (36171686616350505048177639502789642368348130626156107587700485100214454782621224641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanP4_exact : (q11EdgeS003G038082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G038082E0AtanP4 = N3.frac (36171686616350505048177639502789642368348130626156107587700485100214454782621224641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6176fb12ce8a73dc
  have hBridge2 : q11EdgeS003G038082E0AtanP3 = N3.frac (82942394618261287525627674097791957929395904552334555163041169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3f5f8f944faede8c
  have hBridge3 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge10 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82942394618261287525627674097791957929395904552334555163041169 : Int) * (436106128630950397489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (36171686616350505048177639502789642368348130626156107587700485100214454782621224641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E0AtanP3 * (q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (36171686616350505048177639502789642368348130626156107587700485100214454782621224641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36171686616350505048177639502789642368348130626156107587700485100214454782621224641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (36171686616350505048177639502789642368348130626156107587700485100214454782621224641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082E0AtanP3 * (q11EdgeS003G038082E0AtanDown ^ 2)) = q11EdgeS003G038082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E0AtanDown ^ 2) 3 q11EdgeS003G038082E0AtanP3 q11EdgeS003G038082E0AtanP4 q11EdgeS003G038082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_96b9253285aa0f55 : q11EdgeS003G038082E0AtanP5 = N3.frac (15774694216308580295839096426435018871131926180072563974526769523400887846338456213042978824566911326449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanP5_exact : (q11EdgeS003G038082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G038082E0AtanP5 = N3.frac (15774694216308580295839096426435018871131926180072563974526769523400887846338456213042978824566911326449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96b9253285aa0f55
  have hBridge2 : q11EdgeS003G038082E0AtanP4 = N3.frac (36171686616350505048177639502789642368348130626156107587700485100214454782621224641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6176fb12ce8a73dc
  have hBridge3 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge10 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36171686616350505048177639502789642368348130626156107587700485100214454782621224641 : Int) * (436106128630950397489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15774694216308580295839096426435018871131926180072563974526769523400887846338456213042978824566911326449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E0AtanP4 * (q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (15774694216308580295839096426435018871131926180072563974526769523400887846338456213042978824566911326449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15774694216308580295839096426435018871131926180072563974526769523400887846338456213042978824566911326449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15774694216308580295839096426435018871131926180072563974526769523400887846338456213042978824566911326449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082E0AtanP4 * (q11EdgeS003G038082E0AtanDown ^ 2)) = q11EdgeS003G038082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E0AtanDown ^ 2) 4 q11EdgeS003G038082E0AtanP4 q11EdgeS003G038082E0AtanP5 q11EdgeS003G038082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b310339e239aab2 : q11EdgeS003G038082E0AtanP6 = N3.frac (6879440825011378992042810937492164026542049907543181524638149719789813491889804390310474693613956131098120079172012788886561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanP6_exact : (q11EdgeS003G038082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G038082E0AtanP6 = N3.frac (6879440825011378992042810937492164026542049907543181524638149719789813491889804390310474693613956131098120079172012788886561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b310339e239aab2
  have hBridge2 : q11EdgeS003G038082E0AtanP5 = N3.frac (15774694216308580295839096426435018871131926180072563974526769523400887846338456213042978824566911326449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96b9253285aa0f55
  have hBridge3 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20883154183 : Int) * (-20883154183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (436106128630950397489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082E0AtanDown ^ 2) = (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanDown) := pow_two q11EdgeS003G038082E0AtanDown
  have hBridge10 : (q11EdgeS003G038082E0AtanDown ^ 2) = N3.frac (436106128630950397489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15774694216308580295839096426435018871131926180072563974526769523400887846338456213042978824566911326449 : Int) * (436106128630950397489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6879440825011378992042810937492164026542049907543181524638149719789813491889804390310474693613956131098120079172012788886561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082E0AtanP5 * (q11EdgeS003G038082E0AtanDown ^ 2)) = N3.frac (6879440825011378992042810937492164026542049907543181524638149719789813491889804390310474693613956131098120079172012788886561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6879440825011378992042810937492164026542049907543181524638149719789813491889804390310474693613956131098120079172012788886561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6879440825011378992042810937492164026542049907543181524638149719789813491889804390310474693613956131098120079172012788886561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082E0AtanP5 * (q11EdgeS003G038082E0AtanDown ^ 2)) = q11EdgeS003G038082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082E0AtanDown ^ 2) 5 q11EdgeS003G038082E0AtanP5 q11EdgeS003G038082E0AtanP6 q11EdgeS003G038082E0AtanP5_exact hBridge19
def q11EdgeS003G038082E0AtanSeries : QI := ⟨((-2936218636277966178927638158957188024849739795348072296449889566292026156686776600124987584743432197651541175287605788970549559192683978491363205371071299057567 : Rat) / (45045 * 2 ^ 520)), ((-2936218636137347015477658694440154123796680098449582225391072156934989342719701757977247534559090646791505231243643431533817198859544979068251716995390189865057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G038082E0AtanShifted : QI := ⟨((3332187816335331874922938080018837250006517806710950542306271152149826087091927977408719443753859739306086253517215063855048548764214513192059334537928265419207834406293909649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3332187816348742363410105846124261865453029973534634417250072948343138923370199504571915324918457152152450908349822102149429182373964140751091168980556014424816144829608316783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G038082E0AtanPositive : QI := ⟨((19829185162111754566562862781741136591476402840397292140637709378329478230814502148036690622781430199334225917648030992260800033085767954656012602998058929718668774902537695377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19829185162125165055123755487812902062190287072167775617487310495004795993813911105037831677375551894842949023135048206934611512038780553914349533101241382489320677088483823471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G038082E0AtanValue : QI := ⟨((1478632581119 : Rat) / 1099511627776), ((1478632581121 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_20ca4a10123f7158 : q11EdgeS003G038082E0AtanSeries.lo = N3.frac (-2936218636277966178927638158957188024849739795348072296449889566292026156686776600124987584743432197651541175287605788970549559192683978491363205371071299057567) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_824a1c22eab2b77f : q11EdgeS003G038082E0AtanSeries.hi = N3.frac (-2936218636137347015477658694440154123796680098449582225391072156934989342719701757977247534559090646791505231243643431533817198859544979068251716995390189865057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanSeries_exact : atser q11EdgeS003G038082E0AtanRatio = q11EdgeS003G038082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082E0AtanRatio q11EdgeS003G038082E0AtanDown q11EdgeS003G038082E0AtanUp q11EdgeS003G038082E0AtanH0 q11EdgeS003G038082E0AtanP6 q11EdgeS003G038082E0AtanSeries
    q11EdgeS003G038082E0AtanDown_exact q11EdgeS003G038082E0AtanUp_exact q11EdgeS003G038082E0AtanH0_exact q11EdgeS003G038082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082E0AtanDown = N3.frac (-20883154183) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082E0AtanUp = N3.frac (-10441577091) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082E0AtanH0 = N3.frac (8946420158204993198623440851871112543219847451693688021217837820444183785018295795033338852358203636163050678294925528338293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39d518fd465dd352
  have hBridge7 : q11EdgeS003G038082E0AtanP6 = N3.frac (6879440825011378992042810937492164026542049907543181524638149719789813491889804390310474693613956131098120079172012788886561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b310339e239aab2
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-20883154183 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20883154182 rfl
  have hBridge11 : q11EdgeS003G038082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-20883154183 : Int) * (8946420158204993198623440851871112543219847451693688021217837820444183785018295795033338852358203636163050678294925528338293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-186829471549694125487319658667605307283805325599458931434992282634224559528125596563581780879080639678904221842475661354791308502029619 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanH0) = N3.frac (-186829471549694125487319658667605307283805325599458931434992282634224559528125596563581780879080639678904221842475661354791308502029619) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G038082E0AtanDown) = N3.frac (20883154183) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20883154183) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20883154183 : Int) * (6879440825011378992042810937492164026542049907543181524638149719789813491889804390310474693613956131098120079172012788886561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (143664423441537350220277150944367636720603732552105154509375493882208921503948405128563954266659931366320202714797310048765882259634663 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G038082E0AtanDown) * q11EdgeS003G038082E0AtanP6) = N3.frac (143664423441537350220277150944367636720603732552105154509375493882208921503948405128563954266659931366320202714797310048765882259634663) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (143664423441537350220277150944367636720603732552105154509375493882208921503948405128563954266659931366320202714797310048765882259634663 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (143664423441537350220277150944367636720603732552105154509375493882208921503948405128563954266659931366320202714797310048765882259634663 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G038082E0AtanDown) * q11EdgeS003G038082E0AtanP6) / (13 : Rat)) = N3.frac (143664423441537350220277150944367636720603732552105154509375493882208921503948405128563954266659931366320202714797310048765882259634663) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-186829471549694125487319658667605307283805325599458931434992282634224559528125596563581780879080639678904221842475661354791308502029619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (143664423441537350220277150944367636720603732552105154509375493882208921503948405128563954266659931366320202714797310048765882259634663 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2936218636277966178927638158957188024849739795348072296449889566292026156686776600124987584743432197651541175287605788970549559192683978491363205371071299057567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanH0) - (((-q11EdgeS003G038082E0AtanDown) * q11EdgeS003G038082E0AtanP6) / (13 : Rat))) = N3.frac (-2936218636277966178927638158957188024849739795348072296449889566292026156686776600124987584743432197651541175287605788970549559192683978491363205371071299057567) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-186829471549694125487319658667605307283805325599458931434992282634224559528125596563581780879080639678904221842475661354791308502029619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (143664423441537350220277150944367636720603732552105154509375493882208921503948405128563954266659931366320202714797310048765882259634663 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2936218636277966178926642564502738171012713274692027828727415782425440067966026627952383876917409835204000227084537835646180960187870433132725257807012030842977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanH0) + (((-q11EdgeS003G038082E0AtanDown) * q11EdgeS003G038082E0AtanP6) / (13 : Rat))) = N3.frac (-2936218636277966178926642564502738171012713274692027828727415782425440067966026627952383876917409835204000227084537835646180960187870433132725257807012030842977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-10441577091 : Int) * 1099511627776 - (-20883154183 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G038082E0AtanUp - q11EdgeS003G038082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2936218636277966178926642564502738171012713274692027828727415782425440067966026627952383876917409835204000227084537835646180960187870433132725257807012030842977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2936218636137347015477658694440154123796680098449582225391072156934989342719701757977247534559090646791505231243643431533817198859544979068251716995390189865057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanH0) + (((-q11EdgeS003G038082E0AtanDown) * q11EdgeS003G038082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G038082E0AtanUp - q11EdgeS003G038082E0AtanDown)) = N3.frac (-2936218636137347015477658694440154123796680098449582225391072156934989342719701757977247534559090646791505231243643431533817198859544979068251716995390189865057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G038082E0AtanSeries.lo = N3.frac (-2936218636277966178927638158957188024849739795348072296449889566292026156686776600124987584743432197651541175287605788970549559192683978491363205371071299057567) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20ca4a10123f7158
  have hBridge53 : q11EdgeS003G038082E0AtanSeries.hi = N3.frac (-2936218636137347015477658694440154123796680098449582225391072156934989342719701757977247534559090646791505231243643431533817198859544979068251716995390189865057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_824a1c22eab2b77f
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2936218636277966178927638158957188024849739795348072296449889566292026156686776600124987584743432197651541175287605788970549559192683978491363205371071299057567 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2936218636277966178927638158957188024849739795348072296449889566292026156686776600124987584743432197651541175287605788970549559192683978491363205371071299057567 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanH0) - (((-q11EdgeS003G038082E0AtanDown) * q11EdgeS003G038082E0AtanP6) / (13 : Rat))) = q11EdgeS003G038082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2936218636137347015477658694440154123796680098449582225391072156934989342719701757977247534559090646791505231243643431533817198859544979068251716995390189865057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2936218636137347015477658694440154123796680098449582225391072156934989342719701757977247534559090646791505231243643431533817198859544979068251716995390189865057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G038082E0AtanDown * q11EdgeS003G038082E0AtanH0) + (((-q11EdgeS003G038082E0AtanDown) * q11EdgeS003G038082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G038082E0AtanUp - q11EdgeS003G038082E0AtanDown)) = q11EdgeS003G038082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_87c19aeb10acc378 : q11EdgeS003G038082E0AtanShifted.lo = N3.frac (3332187816335331874922938080018837250006517806710950542306271152149826087091927977408719443753859739306086253517215063855048548764214513192059334537928265419207834406293909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92f381ae9d51c3a1 : q11EdgeS003G038082E0AtanShifted.hi = N3.frac (3332187816348742363410105846124261865453029973534634417250072948343138923370199504571915324918457152152450908349822102149429182373964140751091168980556014424816144829608316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanShifted_exact : atanS q11EdgeS003G038082E0AtanReduced = q11EdgeS003G038082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082E0AtanReduced q11EdgeS003G038082E0AtanRatio q11EdgeS003G038082E0AtanIndex q11EdgeS003G038082E0AtanSeries q11EdgeS003G038082E0AtanShifted
    q11EdgeS003G038082E0AtanIndex_exact q11EdgeS003G038082E0AtanRatio_exact q11EdgeS003G038082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082E0AtanSeries.lo = N3.frac (-2936218636277966178927638158957188024849739795348072296449889566292026156686776600124987584743432197651541175287605788970549559192683978491363205371071299057567) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20ca4a10123f7158
  have hBridge9 : q11EdgeS003G038082E0AtanSeries.hi = N3.frac (-2936218636137347015477658694440154123796680098449582225391072156934989342719701757977247534559090646791505231243643431533817198859544979068251716995390189865057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_824a1c22eab2b77f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2936218636277966178927638158957188024849739795348072296449889566292026156686776600124987584743432197651541175287605788970549559192683978491363205371071299057567 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3332187816335331874922938080018837250006517806710950542306271152149826087091927977408719443753859739306086253517215063855048548764214513192059334537928265419207834406293909649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G038082E0AtanSeries.lo) = N3.frac (3332187816335331874922938080018837250006517806710950542306271152149826087091927977408719443753859739306086253517215063855048548764214513192059334537928265419207834406293909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2936218636137347015477658694440154123796680098449582225391072156934989342719701757977247534559090646791505231243643431533817198859544979068251716995390189865057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3332187816348742363410105846124261865453029973534634417250072948343138923370199504571915324918457152152450908349822102149429182373964140751091168980556014424816144829608316783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G038082E0AtanSeries.hi) = N3.frac (3332187816348742363410105846124261865453029973534634417250072948343138923370199504571915324918457152152450908349822102149429182373964140751091168980556014424816144829608316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082E0AtanShifted.lo = N3.frac (3332187816335331874922938080018837250006517806710950542306271152149826087091927977408719443753859739306086253517215063855048548764214513192059334537928265419207834406293909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87c19aeb10acc378
  have hBridge21 : q11EdgeS003G038082E0AtanShifted.hi = N3.frac (3332187816348742363410105846124261865453029973534634417250072948343138923370199504571915324918457152152450908349822102149429182373964140751091168980556014424816144829608316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92f381ae9d51c3a1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3332187816335331874922938080018837250006517806710950542306271152149826087091927977408719443753859739306086253517215063855048548764214513192059334537928265419207834406293909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3332187816335331874922938080018837250006517806710950542306271152149826087091927977408719443753859739306086253517215063855048548764214513192059334537928265419207834406293909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G038082E0AtanSeries.lo) = q11EdgeS003G038082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3332187816348742363410105846124261865453029973534634417250072948343138923370199504571915324918457152152450908349822102149429182373964140751091168980556014424816144829608316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3332187816348742363410105846124261865453029973534634417250072948343138923370199504571915324918457152152450908349822102149429182373964140751091168980556014424816144829608316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G038082E0AtanSeries.hi) = q11EdgeS003G038082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b62893239870a7c4 : q11EdgeS003G038082E0AtanPositive.lo = N3.frac (19829185162111754566562862781741136591476402840397292140637709378329478230814502148036690622781430199334225917648030992260800033085767954656012602998058929718668774902537695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c73ebcd06444b205 : q11EdgeS003G038082E0AtanPositive.hi = N3.frac (19829185162125165055123755487812902062190287072167775617487310495004795993813911105037831677375551894842949023135048206934611512038780553914349533101241382489320677088483823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082E0AtanPositive_exact : atanP q11EdgeS003G038082E0AtanMagnitude = q11EdgeS003G038082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082E0AtanMagnitude q11EdgeS003G038082E0AtanReduced q11EdgeS003G038082E0AtanShifted q11EdgeS003G038082E0AtanPositive
    q11EdgeS003G038082E0AtanReduced_exact q11EdgeS003G038082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082E0AtanMagnitude = N3.frac (11988479640156226010281) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (1 : Int) * 2756333458850000000000 < (11988479640156226010281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9232146181306226010280 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082E0AtanShifted.lo = N3.frac (3332187816335331874922938080018837250006517806710950542306271152149826087091927977408719443753859739306086253517215063855048548764214513192059334537928265419207834406293909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87c19aeb10acc378
  have hBridge24 : q11EdgeS003G038082E0AtanShifted.hi = N3.frac (3332187816348742363410105846124261865453029973534634417250072948343138923370199504571915324918457152152450908349822102149429182373964140751091168980556014424816144829608316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92f381ae9d51c3a1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3332187816348742363410105846124261865453029973534634417250072948343138923370199504571915324918457152152450908349822102149429182373964140751091168980556014424816144829608316783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19829185162111754566562862781741136591476402840397292140637709378329478230814502148036690622781430199334225917648030992260800033085767954656012602998058929718668774902537695377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082E0AtanShifted.hi) = N3.frac (19829185162111754566562862781741136591476402840397292140637709378329478230814502148036690622781430199334225917648030992260800033085767954656012602998058929718668774902537695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3332187816335331874922938080018837250006517806710950542306271152149826087091927977408719443753859739306086253517215063855048548764214513192059334537928265419207834406293909649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19829185162125165055123755487812902062190287072167775617487310495004795993813911105037831677375551894842949023135048206934611512038780553914349533101241382489320677088483823471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082E0AtanShifted.lo) = N3.frac (19829185162125165055123755487812902062190287072167775617487310495004795993813911105037831677375551894842949023135048206934611512038780553914349533101241382489320677088483823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082E0AtanPositive.lo = N3.frac (19829185162111754566562862781741136591476402840397292140637709378329478230814502148036690622781430199334225917648030992260800033085767954656012602998058929718668774902537695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b62893239870a7c4
  have hBridge46 : q11EdgeS003G038082E0AtanPositive.hi = N3.frac (19829185162125165055123755487812902062190287072167775617487310495004795993813911105037831677375551894842949023135048206934611512038780553914349533101241382489320677088483823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c73ebcd06444b205
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19829185162111754566562862781741136591476402840397292140637709378329478230814502148036690622781430199334225917648030992260800033085767954656012602998058929718668774902537695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19829185162111754566562862781741136591476402840397292140637709378329478230814502148036690622781430199334225917648030992260800033085767954656012602998058929718668774902537695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082E0AtanShifted.hi) = q11EdgeS003G038082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19829185162125165055123755487812902062190287072167775617487310495004795993813911105037831677375551894842949023135048206934611512038780553914349533101241382489320677088483823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19829185162125165055123755487812902062190287072167775617487310495004795993813911105037831677375551894842949023135048206934611512038780553914349533101241382489320677088483823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082E0AtanShifted.lo) = q11EdgeS003G038082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082E0AtanValue_exact : atanI q11EdgeS003G038082E0AtanArgument = q11EdgeS003G038082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082E0AtanArgument q11EdgeS003G038082E0AtanMagnitude q11EdgeS003G038082E0AtanPositive q11EdgeS003G038082E0AtanValue
    q11EdgeS003G038082E0AtanMagnitude_exact q11EdgeS003G038082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082E0AtanArgument = N3.frac (11988479640156226010281) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (0 : Int) * 2756333458850000000000 ≤ (11988479640156226010281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11988479640156226010281 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082E0AtanPositive.lo = N3.frac (19829185162111754566562862781741136591476402840397292140637709378329478230814502148036690622781430199334225917648030992260800033085767954656012602998058929718668774902537695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b62893239870a7c4
  have hBridge10 : q11EdgeS003G038082E0AtanPositive.hi = N3.frac (19829185162125165055123755487812902062190287072167775617487310495004795993813911105037831677375551894842949023135048206934611512038780553914349533101241382489320677088483823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c73ebcd06444b205
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1478632581119 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19829185162111754566562862781741136591476402840397292140637709378329478230814502148036690622781430199334225917648030992260800033085767954656012602998058929718668774902537695377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10421743957661947302084748271831866309691014145201073894538094146492436428866814204062755043723460167508001477620075647125799362283892561832964521391375580872957197164899991552 rfl
  have hInt13 : (19829185162111754566562862781741136591476402840397292140637709378329478230814502148036690622781430199334225917648030992260800033085767954656012602998058929718668774902537695377 : Int) * 1099511627776 < ((1478632581119 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4323244035606223751389664717528054071468849951199911449689391821096598257038042328408935087158575108378167591032518692735219769827048191175753831134968611127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G038082E0AtanPositive.lo) = N3.frac (1478632581119) 1099511627776 := root129_rdn_cert (1478632581119 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1478632581121 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19829185162125165055123755487812902062190287072167775617487310495004795993813911105037831677375551894842949023135048206934611512038780553914349533101241382489320677088483823471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10421744071252343197262706661205654366114692110217024682296539056430528181200950097755093342674595012913887349903573409045627459743760165229120452644745562013317128443444330495 rfl
  have hInt17 : (19829185162125165055123755487812902062190287072167775617487310495004795993813911105037831677375551894842949023135048206934611512038780553914349533101241382489320677088483823471 : Int) * 1099511627776 ≤ (1478632581121 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4323243922015827856211706328154266015045171986183960661930946911158506504703906434716596788207440262972281718749020930815391672367180587779597899881598629986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G038082E0AtanPositive.hi) = N3.frac (1478632581121) 1099511627776 := root129_rup_cert (1478632581121 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082E0AtanValue.lo = N3.frac (1478632581119) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G038082E0AtanValue.hi = N3.frac (1478632581121) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1478632581119 : Int) * 1099511627776 = (1478632581119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082E0AtanPositive.lo) = q11EdgeS003G038082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1478632581121 : Int) * 1099511627776 = (1478632581121 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082E0AtanPositive.hi) = q11EdgeS003G038082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082E0 : EV := ⟨⟨((381565099109 : Rat) / 1099511627776), ((190782550921 : Rat) / 549755813888)⟩, ⟨((1855823656529 : Rat) / 2199023255552), ((1855823658939 : Rat) / 2199023255552)⟩, ⟨((1478632581119 : Rat) / 1099511627776), ((1478632581121 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G038082E0AtU_exact : edge q11EdgeS003G038082E0U q11EdgeS003G038082Y = q11EdgeS003G038082E0 := by
  refine q11Edge082_exact q11EdgeS003G038082E0U q11EdgeS003G038082Y q11EdgeS003G038082E0LogArgument q11EdgeS003G038082E0AtanArgument q11EdgeS003G038082E0LogValue q11EdgeS003G038082E0AtanValue q11EdgeS003G038082E0
    q11EdgeS003G038082E0LogArgument_exact q11EdgeS003G038082E0AtanArgument_exact q11EdgeS003G038082E0LogValue_exact q11EdgeS003G038082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082E0U = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge5 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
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
  have hInt17 : 0 < (5289749399758814845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5289749399758814844999 rfl
  have hInt18 : (0 : Int) * 5289749399758814845000 ≤ (11988479640156226010281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11988479640156226010281 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082E0LogValue.lo = N3.frac (1855823656529) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G038082E0LogValue.hi = N3.frac (1855823658939) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1855823656529 : Int) * (2199023255552 : Int) = (1855823656529 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.lo) = N3.frac (1855823656529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1855823658939 : Int) * (2199023255552 : Int) = (1855823658939 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.hi) = N3.frac (1855823658939) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082E0AtanValue.lo = N3.frac (1478632581119) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G038082E0AtanValue.hi = N3.frac (1478632581121) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1855823656529 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-343199599023 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.lo) - (1 : Rat)) = N3.frac (-343199599023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11988479640156226010281 : Int) * (-343199599023 : Int) * (11632281946111866904061086269440000 : Int) = (-4114441405397016095805402275555463 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.lo) - (1 : Rat))) = N3.frac (-4114441405397016095805402275555463) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (1478632581119 : Int) * (9087720270399896018797723648 : Int) = (6368131963568806989770546875 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082E0AtanValue.lo) = N3.frac (6368131963568806989770546875) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4114441405397016095805402275555463 : Int) * 9087720270399896018797723648 + (6368131963568806989770546875 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (4036767507971056851100897724444537 : Int) * 11632281946111866904061086269440000 * 9087720270399896018797723648 := rfl
  have hBridge57 : ((q11EdgeS003G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082E0AtanValue.lo)) = N3.frac (4036767507971056851100897724444537) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1855823658939 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-343199596613 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.hi) - (1 : Rat)) = N3.frac (-343199596613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11988479640156226010281 : Int) * (-343199596613 : Int) * (11632281946111866904061086269440000 : Int) = (-4114441376504780163028897590778253 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.hi) - (1 : Rat))) = N3.frac (-4114441376504780163028897590778253) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (1478632581121 : Int) * (9087720270399896018797723648 : Int) = (6368131963577420531829453125 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082E0AtanValue.hi) = N3.frac (6368131963577420531829453125) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4114441376504780163028897590778253 : Int) * 9087720270399896018797723648 + (6368131963577420531829453125 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (4036767536874318117712802409221747 : Int) * 11632281946111866904061086269440000 * 9087720270399896018797723648 := rfl
  have hBridge77 : ((q11EdgeS003G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082E0AtanValue.hi)) = N3.frac (4036767536874318117712802409221747) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (381565099109 : Int) * 11632281946111866904061086269440000 ≤ (4036767507971056851100897724444537 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10517880999899537629834504371699712 rfl
  have hInt80 : (4036767507971056851100897724444537 : Int) * 1099511627776 < ((381565099109 : Int)+1) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114400946212329274226581897740287 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082E0AtanValue.lo))) = N3.frac (381565099109) 1099511627776 := root129_rdn_cert (381565099109 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((381565101842 : Int)-1) * 11632281946111866904061086269440000 < (4036767536874318117712802409221747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10595447509745996154097151269404671 rfl
  have hInt84 : (4036767536874318117712802409221747 : Int) * 1099511627776 ≤ (381565101842 : Int) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1036834436365870749963935000035328 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082E0AtanValue.hi))) = N3.frac (381565101842) 1099511627776 := root129_rup_cert (381565101842 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082E0.g.lo = N3.frac (381565099109) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (381565099109 : Int) * 1099511627776 = (381565099109 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082E0AtanValue.lo))) = q11EdgeS003G038082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082E0.g.hi = N3.frac (190782550921) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (381565101842 : Int) * 549755813888 = (190782550921 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082E0AtanValue.hi))) = q11EdgeS003G038082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082E0.l.lo = N3.frac (1855823656529) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1855823656529 : Int) * 2199023255552 = (1855823656529 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.lo) = q11EdgeS003G038082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082E0.l.hi = N3.frac (1855823658939) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1855823658939 : Int) * 2199023255552 = (1855823658939 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082E0LogValue.hi) = q11EdgeS003G038082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082E0.a.lo = N3.frac (1478632581119) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1478632581119 : Int) * 1099511627776 = (1478632581119 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G038082E0AtanValue.lo = q11EdgeS003G038082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082E0.a.hi = N3.frac (1478632581121) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1478632581121 : Int) * 1099511627776 = (1478632581121 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G038082E0AtanValue.hi = q11EdgeS003G038082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082E0_exact : edge (q11EdgeS003G038082X) q11EdgeS003G038082Y = q11EdgeS003G038082E0 := by
  rw [q11EdgeS003G038082E0U_exact]
  exact q11EdgeS003G038082E0AtU_exact

end Li2Lean.P0.Q11Data
end
