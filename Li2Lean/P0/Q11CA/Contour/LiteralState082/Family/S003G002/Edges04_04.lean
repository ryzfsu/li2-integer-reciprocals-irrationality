/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G002.Coordinates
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
def q11EdgeS003G002082P04U : Rat := ((8242031097024101594659 : Rat) / 5044400025523104205000)
def q11EdgeS003G002082P04LogArgument : Rat := ((69095267473540869401536615108711106737326281 : Rat) / 25445971617497494354832848259288682025000000)
def q11EdgeS003G002082P04AtanArgument : Rat := ((8242031097024101594659 : Rat) / 1078976769550000000000)
theorem q11EdgeS003G002082P04U_exact : q11EdgeS003G002082X - pinnedEdge 4 = q11EdgeS003G002082P04U := by
  have hBridge1 : q11EdgeS003G002082X = N3.frac (12025331116166429748409) (5044400025523104205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025331116166429748409 : Int) * 32 - (24 : Int) * 5044400025523104205000) * (5044400025523104205000 : Int) = (8242031097024101594659 : Int) * 5044400025523104205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G002082X - pinnedEdge 4) = N3.frac (8242031097024101594659) (5044400025523104205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G002082P04U = N3.frac (8242031097024101594659) (5044400025523104205000) := rfl
  have hInt9 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8242031097024101594659 : Int) * 5044400025523104205000 = (8242031097024101594659 : Int) * 5044400025523104205000 := rfl
  have hBridge12 : (q11EdgeS003G002082X - pinnedEdge 4) = q11EdgeS003G002082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G002082P04LogArgument_exact : q11EdgeS003G002082P04U ^ 2 + q11EdgeS003G002082Y ^ 2 = q11EdgeS003G002082P04LogArgument := by
  have hBridge1 : q11EdgeS003G002082P04U = N3.frac (8242031097024101594659) (5044400025523104205000) := rfl
  have hInt2 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8242031097024101594659 : Int) * (8242031097024101594659 : Int) * (25445971617497494354832848259288682025000000 : Int) = (67931076604312315594334115108711106737326281 : Int) * 5044400025523104205000 * 5044400025523104205000 := rfl
  have hBridge6 : (q11EdgeS003G002082P04U * q11EdgeS003G002082P04U) = N3.frac (67931076604312315594334115108711106737326281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04U ^ 2) = (q11EdgeS003G002082P04U * q11EdgeS003G002082P04U) := pow_two q11EdgeS003G002082P04U
  have hBridge8 : (q11EdgeS003G002082P04U ^ 2) = N3.frac (67931076604312315594334115108711106737326281) (25445971617497494354832848259288682025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt10 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (215795353910000000 : Int) * (215795353910000000 : Int) * (1017838864699899774193313930371547281 : Int) = (46567634769142152288100000000000000 : Int) * 1008880005104620841 * 1008880005104620841 := rfl
  have hBridge14 : (q11EdgeS003G002082Y * q11EdgeS003G002082Y) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G002082Y ^ 2) = (q11EdgeS003G002082Y * q11EdgeS003G002082Y) := pow_two q11EdgeS003G002082Y
  have hBridge16 : (q11EdgeS003G002082Y ^ 2) = N3.frac (46567634769142152288100000000000000) (1017838864699899774193313930371547281) := hBridge15.trans hBridge14
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1017838864699899774193313930371547281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((67931076604312315594334115108711106737326281 : Int) * 1017838864699899774193313930371547281 + (46567634769142152288100000000000000 : Int) * 25445971617497494354832848259288682025000000) * (25445971617497494354832848259288682025000000 : Int) = (69095267473540869401536615108711106737326281 : Int) * 25445971617497494354832848259288682025000000 * 1017838864699899774193313930371547281 := rfl
  have hBridge21 : ((q11EdgeS003G002082P04U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = N3.frac (69095267473540869401536615108711106737326281) (25445971617497494354832848259288682025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G002082P04LogArgument = N3.frac (69095267473540869401536615108711106737326281) (25445971617497494354832848259288682025000000) := rfl
  have hInt23 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69095267473540869401536615108711106737326281 : Int) * 25445971617497494354832848259288682025000000 = (69095267473540869401536615108711106737326281 : Int) * 25445971617497494354832848259288682025000000 := rfl
  have hBridge26 : ((q11EdgeS003G002082P04U ^ 2) + (q11EdgeS003G002082Y ^ 2)) = q11EdgeS003G002082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G002082P04AtanArgument_exact : q11EdgeS003G002082P04U / q11EdgeS003G002082Y = q11EdgeS003G002082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G002082P04U = N3.frac (8242031097024101594659) (5044400025523104205000) := rfl
  have hBridge2 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
  have hInt3 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (215795353910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8242031097024101594659 : Int) * 1008880005104620841 * (1078976769550000000000 : Int) = (8242031097024101594659 : Int) * 5044400025523104205000 * (215795353910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G002082P04U / q11EdgeS003G002082Y) = N3.frac (8242031097024101594659) (1078976769550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G002082P04AtanArgument = N3.frac (8242031097024101594659) (1078976769550000000000) := rfl
  have hInt10 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8242031097024101594659 : Int) * 1078976769550000000000 = (8242031097024101594659 : Int) * 1078976769550000000000 := rfl
  have hBridge13 : (q11EdgeS003G002082P04U / q11EdgeS003G002082Y) = q11EdgeS003G002082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G002082P04LogK : Int := 2
def q11EdgeS003G002082P04LogDown : Rat := ((746395649117 : Rat) / 1099511627776)
def q11EdgeS003G002082P04LogUp : Rat := ((373197824559 : Rat) / 549755813888)
def q11EdgeS003G002082P04LogY : Rat := ((-353115978659 : Rat) / 1845907276893)
theorem q11EdgeS003G002082P04LogK_exact : logRed q11EdgeS003G002082P04LogArgument = q11EdgeS003G002082P04LogK := by
  have hBridge1 : q11EdgeS003G002082P04LogArgument = N3.frac (69095267473540869401536615108711106737326281) (25445971617497494354832848259288682025000000) := rfl
  have hInt2 : (25445971617497494354832848259288682025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9255366735467034181675170361580010605920121 : Int) * 69095267473540869401536615108711106737326281 + (-25131759547867478017945512037146661080076536 : Int) * 25445971617497494354832848259288682025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G002082P04LogArgument.num = (69095267473540869401536615108711106737326281 : Int) ∧ q11EdgeS003G002082P04LogArgument.den = (25445971617497494354832848259288682025000000 : Nat) := N3.canonical hInt2 (9255366735467034181675170361580010605920121) (-25131759547867478017945512037146661080076536) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69095267473540869401536615108711106737326281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69095267473540869401536615108711106737326281 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69095267473540869401536615108711106737326281 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25445971617497494354832848259288682025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25445971617497494354832848259288682025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25445971617497494354832848259288682025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50891943234994988709665696518577364050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69095267473540869401536615108711106737326281 : Int) * 1 * (50891943234994988709665696518577364050000000 : Int) = (69095267473540869401536615108711106737326281 : Int) * 25445971617497494354832848259288682025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G002082P04LogArgument / pow2z (1 : Int)) = N3.frac (69095267473540869401536615108711106737326281) (50891943234994988709665696518577364050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50891943234994988709665696518577364050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50891943234994988709665696518577364049999999 rfl
  have hInt41 : (4 : Int) * 50891943234994988709665696518577364050000000 < (69095267473540869401536615108711106737326281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3718029480642653365947059251823864011978842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G002082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G002082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G002082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69095267473540869401536615108711106737326281 : Int) - (Nat.log2 25445971617497494354832848259288682025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G002082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G002082P04LogDown_exact : rdn (q11EdgeS003G002082P04LogArgument / pow2z q11EdgeS003G002082P04LogK) = q11EdgeS003G002082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G002082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P04LogArgument = N3.frac (69095267473540869401536615108711106737326281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101783886469989977419331393037154728100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69095267473540869401536615108711106737326281 : Int) * 1 * (101783886469989977419331393037154728100000000 : Int) = (69095267473540869401536615108711106737326281 : Int) * 25445971617497494354832848259288682025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P04LogArgument / pow2z q11EdgeS003G002082P04LogK) = N3.frac (69095267473540869401536615108711106737326281) (101783886469989977419331393037154728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101783886469989977419331393037154728100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (746395649117 : Int) * 101783886469989977419331393037154728100000000 ≤ (69095267473540869401536615108711106737326281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31825389759727023741186787122959592634381056 rfl
  have hInt18 : (69095267473540869401536615108711106737326281 : Int) * 1099511627776 < ((746395649117 : Int)+1) * 101783886469989977419331393037154728100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69958496710262953678144605914195135465618943 rfl
  have hBridge19 : (rdn (q11EdgeS003G002082P04LogArgument / pow2z q11EdgeS003G002082P04LogK)) = N3.frac (746395649117) 1099511627776 := root129_rdn_cert (746395649117 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P04LogDown = N3.frac (746395649117) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746395649117 : Int) * 1099511627776 = (746395649117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G002082P04LogArgument / pow2z q11EdgeS003G002082P04LogK)) = q11EdgeS003G002082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P04LogUp_exact : rup (q11EdgeS003G002082P04LogArgument / pow2z q11EdgeS003G002082P04LogK) = q11EdgeS003G002082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G002082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G002082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G002082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P04LogArgument = N3.frac (69095267473540869401536615108711106737326281) (25445971617497494354832848259288682025000000) := rfl
  have hInt10 : (25445971617497494354832848259288682025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101783886469989977419331393037154728100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69095267473540869401536615108711106737326281 : Int) * 1 * (101783886469989977419331393037154728100000000 : Int) = (69095267473540869401536615108711106737326281 : Int) * 25445971617497494354832848259288682025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P04LogArgument / pow2z q11EdgeS003G002082P04LogK) = N3.frac (69095267473540869401536615108711106737326281) (101783886469989977419331393037154728100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101783886469989977419331393037154728100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((746395649118 : Int)-1) * 101783886469989977419331393037154728100000000 < (69095267473540869401536615108711106737326281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31825389759727023741186787122959592634381055 rfl
  have hInt18 : (69095267473540869401536615108711106737326281 : Int) * 1099511627776 ≤ (746395649118 : Int) * 101783886469989977419331393037154728100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69958496710262953678144605914195135465618944 rfl
  have hBridge19 : (rup (q11EdgeS003G002082P04LogArgument / pow2z q11EdgeS003G002082P04LogK)) = N3.frac (746395649118) 1099511627776 := root129_rup_cert (746395649118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G002082P04LogUp = N3.frac (373197824559) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746395649118 : Int) * 549755813888 = (373197824559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G002082P04LogArgument / pow2z q11EdgeS003G002082P04LogK)) = q11EdgeS003G002082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G002082P04LogY_exact : logCoordinate q11EdgeS003G002082P04LogDown = q11EdgeS003G002082P04LogY := by
  have hBridge1 : q11EdgeS003G002082P04LogDown = N3.frac (746395649117) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((746395649117 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-353115978659 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G002082P04LogDown - (1 : Rat)) = N3.frac (-353115978659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((746395649117 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1845907276893 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G002082P04LogDown + (1 : Rat)) = N3.frac (1845907276893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-353115978659 : Int) * 1099511627776 * (1845907276893 : Int) = (-353115978659 : Int) * 1099511627776 * (1845907276893 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G002082P04LogDown - (1 : Rat)) / (q11EdgeS003G002082P04LogDown + (1 : Rat))) = N3.frac (-353115978659) (1845907276893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G002082P04LogDown = ((q11EdgeS003G002082P04LogDown - (1 : Rat)) / (q11EdgeS003G002082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G002082P04LogDown = N3.frac (-353115978659) (1845907276893) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt23 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-353115978659 : Int) * 1845907276893 = (-353115978659 : Int) * 1845907276893 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G002082P04LogDown = q11EdgeS003G002082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G002082P04LogH0 : Rat := ((19893012997021134043856336241956804596137566562671231713189269340983324297020972394909546391025670614267077355485857123829132 : Rat) / 19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985)
def q11EdgeS003G002082P04LogH1 : Rat := ((1965438553945365243092379326002860857421610897696912999221527893862445859038370717410463085223288787 : Rat) / 5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265)
def q11EdgeS003G002082P04LogH2 : Rat := ((347566434715155967892769428614931812758116181423634459611884841735477131872 : Rat) / 1692300611326502363835297408861609934656951479207454122635757760170526707985)
def q11EdgeS003G002082P04LogH3 : Rat := ((14606218833893999447027266294612815467757348364655 : Rat) / 99331671415983332303989821983346574795211813171253)
def q11EdgeS003G002082P04LogH4 : Rat := ((476584302138402054074228 : Rat) / 4164567824861315143229771)
def q11EdgeS003G002082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P04LogP1 : Rat := ((124690894384303343438281 : Rat) / 3407373674886530571733449)
def q11EdgeS003G002082P04LogP2 : Rat := ((15547819142357491068705643204269356138856234961 : Rat) / 11610195360309740139427381790261287963076705435601)
def q11EdgeS003G002082P04LogP3 : Rat := ((1938671474585947708535612514313175543207695520591546103799824137942041 : Rat) / 39560274031009146167578380986375297173798865747706719749926804783207117849)
def q11EdgeS003G002082P04LogP4 : Rat := ((241734680083458029126359073013726925909388680728606514667085374492053249417364219544438671521 : Rat) / 134796636304557816659267021190452691304499889099654772776088842529466543994624309665376739158231201)
def q11EdgeS003G002082P04LogP5 : Rat := ((30142113463309822044299908694202114304599560989151153592918927416292748903963959361465792707531355804155320095895401 : Rat) / 459302510007404289746530505347143571301765501449864592783244779492349861423272315311574067704162379488628143931411287142249)
def q11EdgeS003G002082P04LogP6 : Rat := ((3758447086373252891930651306370875370505153099074110066629748377010014708466542733953976659626442878804126184122256238467175029574675245681 : Rat) / 1565015281408536638752468482637035039036602475463167932850517040525882211519606371178913577688955969634271541755696070994692992517238641337374386801)
theorem q11EdgeS003G002082P04LogH6_exact : hsum (q11EdgeS003G002082P04LogY ^ 2) 6 0 = q11EdgeS003G002082P04LogH6 := by
  have hBridge1 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt2 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge6 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge8 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G002082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G002082P04LogH5_exact : hsum (q11EdgeS003G002082P04LogY ^ 2) 5 1 = q11EdgeS003G002082P04LogH5 := by
  have hBridge1 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt2 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge6 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge8 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124690894384303343438281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3407373674886530571733449 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH6)) = q11EdgeS003G002082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P04LogY ^ 2) 5 0 q11EdgeS003G002082P04LogH6 q11EdgeS003G002082P04LogH5 q11EdgeS003G002082P04LogH6_exact hBridge32
theorem q11EdgeS003G002082P04LogH4_exact : hsum (q11EdgeS003G002082P04LogY ^ 2) 4 2 = q11EdgeS003G002082P04LogH4 := by
  have hBridge1 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt2 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge6 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge8 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P04LogH4 = N3.frac (476584302138402054074228) (4164567824861315143229771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37481110423751836289067939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124690894384303343438281 : Int) * (1 : Int) * (37481110423751836289067939 : Int) = (124690894384303343438281 : Int) * 3407373674886530571733449 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH5) = N3.frac (124690894384303343438281) (37481110423751836289067939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37481110423751836289067939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4164567824861315143229771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37481110423751836289067939 + (124690894384303343438281 : Int) * 9) * (4164567824861315143229771 : Int) = (476584302138402054074228 : Int) * 9 * 37481110423751836289067939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH5)) = N3.frac (476584302138402054074228) (4164567824861315143229771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4164567824861315143229771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4164567824861315143229771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (476584302138402054074228 : Int) * 4164567824861315143229771 = (476584302138402054074228 : Int) * 4164567824861315143229771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH5)) = q11EdgeS003G002082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P04LogY ^ 2) 4 1 q11EdgeS003G002082P04LogH5 q11EdgeS003G002082P04LogH4 q11EdgeS003G002082P04LogH5_exact hBridge32
theorem q11EdgeS003G002082P04LogH3_exact : hsum (q11EdgeS003G002082P04LogY ^ 2) 3 3 = q11EdgeS003G002082P04LogH3 := by
  have hBridge1 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt2 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge6 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge8 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P04LogH3 = N3.frac (14606218833893999447027266294612815467757348364655) (99331671415983332303989821983346574795211813171253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P04LogH4 = N3.frac (476584302138402054074228) (4164567824861315143229771) := rfl
  have hInt19 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4164567824861315143229771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14190238773711904614855688854763796399315973310179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124690894384303343438281 : Int) * (476584302138402054074228 : Int) * (14190238773711904614855688854763796399315973310179 : Int) = (59425722883156404595939634264145581205910722068 : Int) * 3407373674886530571733449 * 4164567824861315143229771 := rfl
  have hBridge23 : ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH4) = N3.frac (59425722883156404595939634264145581205910722068) (14190238773711904614855688854763796399315973310179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14190238773711904614855688854763796399315973310179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99331671415983332303989821983346574795211813171253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14190238773711904614855688854763796399315973310179 + (59425722883156404595939634264145581205910722068 : Int) * 7) * (99331671415983332303989821983346574795211813171253 : Int) = (14606218833893999447027266294612815467757348364655 : Int) * 7 * 14190238773711904614855688854763796399315973310179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH4)) = N3.frac (14606218833893999447027266294612815467757348364655) (99331671415983332303989821983346574795211813171253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99331671415983332303989821983346574795211813171253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99331671415983332303989821983346574795211813171253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14606218833893999447027266294612815467757348364655 : Int) * 99331671415983332303989821983346574795211813171253 = (14606218833893999447027266294612815467757348364655 : Int) * 99331671415983332303989821983346574795211813171253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH4)) = q11EdgeS003G002082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P04LogY ^ 2) 3 2 q11EdgeS003G002082P04LogH4 q11EdgeS003G002082P04LogH3 q11EdgeS003G002082P04LogH4_exact hBridge32
theorem q11EdgeS003G002082P04LogH2_exact : hsum (q11EdgeS003G002082P04LogY ^ 2) 2 4 = q11EdgeS003G002082P04LogH2 := by
  have hBridge1 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt2 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge6 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge8 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P04LogH2 = N3.frac (347566434715155967892769428614931812758116181423634459611884841735477131872) (1692300611326502363835297408861609934656951479207454122635757760170526707985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P04LogH3 = N3.frac (14606218833893999447027266294612815467757348364655) (99331671415983332303989821983346574795211813171253) := rfl
  have hInt19 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99331671415983332303989821983346574795211813171253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338460122265300472767059481772321986931390295841490824527151552034105341597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124690894384303343438281 : Int) * (14606218833893999447027266294612815467757348364655 : Int) * (338460122265300472767059481772321986931390295841490824527151552034105341597 : Int) = (1821262489971099025141989368521965165345177116428727016946657940274358055 : Int) * 3407373674886530571733449 * 99331671415983332303989821983346574795211813171253 := rfl
  have hBridge23 : ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH3) = N3.frac (1821262489971099025141989368521965165345177116428727016946657940274358055) (338460122265300472767059481772321986931390295841490824527151552034105341597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338460122265300472767059481772321986931390295841490824527151552034105341597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1692300611326502363835297408861609934656951479207454122635757760170526707985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 338460122265300472767059481772321986931390295841490824527151552034105341597 + (1821262489971099025141989368521965165345177116428727016946657940274358055 : Int) * 5) * (1692300611326502363835297408861609934656951479207454122635757760170526707985 : Int) = (347566434715155967892769428614931812758116181423634459611884841735477131872 : Int) * 5 * 338460122265300472767059481772321986931390295841490824527151552034105341597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH3)) = N3.frac (347566434715155967892769428614931812758116181423634459611884841735477131872) (1692300611326502363835297408861609934656951479207454122635757760170526707985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1692300611326502363835297408861609934656951479207454122635757760170526707985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1692300611326502363835297408861609934656951479207454122635757760170526707985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347566434715155967892769428614931812758116181423634459611884841735477131872 : Int) * 1692300611326502363835297408861609934656951479207454122635757760170526707985 = (347566434715155967892769428614931812758116181423634459611884841735477131872 : Int) * 1692300611326502363835297408861609934656951479207454122635757760170526707985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH3)) = q11EdgeS003G002082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P04LogY ^ 2) 2 3 q11EdgeS003G002082P04LogH3 q11EdgeS003G002082P04LogH2 q11EdgeS003G002082P04LogH3_exact hBridge32
theorem q11EdgeS003G002082P04LogH1_exact : hsum (q11EdgeS003G002082P04LogY ^ 2) 1 5 = q11EdgeS003G002082P04LogH1 := by
  have hBridge1 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt2 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge6 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge8 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P04LogH1 = N3.frac (1965438553945365243092379326002860857421610897696912999221527893862445859038370717410463085223288787) (5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P04LogH2 = N3.frac (347566434715155967892769428614931812758116181423634459611884841735477131872) (1692300611326502363835297408861609934656951479207454122635757760170526707985) := rfl
  have hInt19 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1692300611326502363835297408861609934656951479207454122635757760170526707985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124690894384303343438281 : Int) * (347566434715155967892769428614931812758116181423634459611884841735477131872 : Int) * (5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 : Int) = (43338369602596375913942171990850259190779145720354202229149954090422916892801857367128100929992032 : Int) * 3407373674886530571733449 * 1692300611326502363835297408861609934656951479207454122635757760170526707985 := rfl
  have hBridge23 : ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH2) = N3.frac (43338369602596375913942171990850259190779145720354202229149954090422916892801857367128100929992032) (5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 + (43338369602596375913942171990850259190779145720354202229149954090422916892801857367128100929992032 : Int) * 3) * (5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 : Int) = (1965438553945365243092379326002860857421610897696912999221527893862445859038370717410463085223288787 : Int) * 3 * 5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH2)) = N3.frac (1965438553945365243092379326002860857421610897696912999221527893862445859038370717410463085223288787) (5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1965438553945365243092379326002860857421610897696912999221527893862445859038370717410463085223288787 : Int) * 5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 = (1965438553945365243092379326002860857421610897696912999221527893862445859038370717410463085223288787 : Int) * 5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH2)) = q11EdgeS003G002082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P04LogY ^ 2) 1 4 q11EdgeS003G002082P04LogH2 q11EdgeS003G002082P04LogH1 q11EdgeS003G002082P04LogH2_exact hBridge32
theorem q11EdgeS003G002082P04LogH0_exact : hsum (q11EdgeS003G002082P04LogY ^ 2) 0 6 = q11EdgeS003G002082P04LogH0 := by
  have hBridge1 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt2 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge6 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge8 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G002082P04LogH0 = N3.frac (19893012997021134043856336241956804596137566562671231713189269340983324297020972394909546391025670614267077355485857123829132) (19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G002082P04LogH1 = N3.frac (1965438553945365243092379326002860857421610897696912999221527893862445859038370717410463085223288787) (5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265) := rfl
  have hInt19 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124690894384303343438281 : Int) * (1965438553945365243092379326002860857421610897696912999221527893862445859038370717410463085223288787 : Int) * (19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 : Int) = (245072291148839426921420179884551823784264556204801910794909329366135780580990017692211272569835491697984531753263173855147 : Int) * 3407373674886530571733449 * 5766300553028306601535311462036031794692495255929676390977133819316068826436706580130004952879890265 := rfl
  have hBridge23 : ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH1) = N3.frac (245072291148839426921420179884551823784264556204801910794909329366135780580990017692211272569835491697984531753263173855147) (19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 + (245072291148839426921420179884551823784264556204801910794909329366135780580990017692211272569835491697984531753263173855147 : Int) * 1) * (19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 : Int) = (19893012997021134043856336241956804596137566562671231713189269340983324297020972394909546391025670614267077355485857123829132 : Int) * 1 * 19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH1)) = N3.frac (19893012997021134043856336241956804596137566562671231713189269340983324297020972394909546391025670614267077355485857123829132) (19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19893012997021134043856336241956804596137566562671231713189269340983324297020972394909546391025670614267077355485857123829132 : Int) * 19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 = (19893012997021134043856336241956804596137566562671231713189269340983324297020972394909546391025670614267077355485857123829132 : Int) * 19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G002082P04LogY ^ 2) * q11EdgeS003G002082P04LogH1)) = q11EdgeS003G002082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G002082P04LogY ^ 2) 0 5 q11EdgeS003G002082P04LogH1 q11EdgeS003G002082P04LogH0 q11EdgeS003G002082P04LogH1_exact hBridge32
theorem q11EdgeS003G002082P04LogP0_exact : (q11EdgeS003G002082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P04LogP0 := by
  have hBridge1 : q11EdgeS003G002082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G002082P04LogP1_exact : (q11EdgeS003G002082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P04LogP1 := by
  have hBridge1 : q11EdgeS003G002082P04LogP1 = N3.frac (124690894384303343438281) (3407373674886530571733449) := rfl
  have hBridge2 : q11EdgeS003G002082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt4 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge8 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge10 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124690894384303343438281 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1 * 3407373674886530571733449 := rfl
  have hBridge15 : (q11EdgeS003G002082P04LogP0 * (q11EdgeS003G002082P04LogY ^ 2)) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124690894384303343438281 : Int) * 3407373674886530571733449 = (124690894384303343438281 : Int) * 3407373674886530571733449 := rfl
  have hBridge19 : (q11EdgeS003G002082P04LogP0 * (q11EdgeS003G002082P04LogY ^ 2)) = q11EdgeS003G002082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P04LogY ^ 2) 0 q11EdgeS003G002082P04LogP0 q11EdgeS003G002082P04LogP1 q11EdgeS003G002082P04LogP0_exact hBridge19
theorem q11EdgeS003G002082P04LogP2_exact : (q11EdgeS003G002082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P04LogP2 := by
  have hBridge1 : q11EdgeS003G002082P04LogP2 = N3.frac (15547819142357491068705643204269356138856234961) (11610195360309740139427381790261287963076705435601) := rfl
  have hBridge2 : q11EdgeS003G002082P04LogP1 = N3.frac (124690894384303343438281) (3407373674886530571733449) := rfl
  have hBridge3 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt4 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge8 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge10 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge9.trans hBridge8
  have hInt11 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11610195360309740139427381790261287963076705435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124690894384303343438281 : Int) * (124690894384303343438281 : Int) * (11610195360309740139427381790261287963076705435601 : Int) = (15547819142357491068705643204269356138856234961 : Int) * 3407373674886530571733449 * 3407373674886530571733449 := rfl
  have hBridge15 : (q11EdgeS003G002082P04LogP1 * (q11EdgeS003G002082P04LogY ^ 2)) = N3.frac (15547819142357491068705643204269356138856234961) (11610195360309740139427381790261287963076705435601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11610195360309740139427381790261287963076705435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11610195360309740139427381790261287963076705435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15547819142357491068705643204269356138856234961 : Int) * 11610195360309740139427381790261287963076705435601 = (15547819142357491068705643204269356138856234961 : Int) * 11610195360309740139427381790261287963076705435601 := rfl
  have hBridge19 : (q11EdgeS003G002082P04LogP1 * (q11EdgeS003G002082P04LogY ^ 2)) = q11EdgeS003G002082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P04LogY ^ 2) 1 q11EdgeS003G002082P04LogP1 q11EdgeS003G002082P04LogP2 q11EdgeS003G002082P04LogP1_exact hBridge19
theorem q11EdgeS003G002082P04LogP3_exact : (q11EdgeS003G002082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P04LogP3 := by
  have hBridge1 : q11EdgeS003G002082P04LogP3 = N3.frac (1938671474585947708535612514313175543207695520591546103799824137942041) (39560274031009146167578380986375297173798865747706719749926804783207117849) := rfl
  have hBridge2 : q11EdgeS003G002082P04LogP2 = N3.frac (15547819142357491068705643204269356138856234961) (11610195360309740139427381790261287963076705435601) := rfl
  have hBridge3 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt4 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge8 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge10 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge9.trans hBridge8
  have hInt11 : (11610195360309740139427381790261287963076705435601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39560274031009146167578380986375297173798865747706719749926804783207117849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15547819142357491068705643204269356138856234961 : Int) * (124690894384303343438281 : Int) * (39560274031009146167578380986375297173798865747706719749926804783207117849 : Int) = (1938671474585947708535612514313175543207695520591546103799824137942041 : Int) * 11610195360309740139427381790261287963076705435601 * 3407373674886530571733449 := rfl
  have hBridge15 : (q11EdgeS003G002082P04LogP2 * (q11EdgeS003G002082P04LogY ^ 2)) = N3.frac (1938671474585947708535612514313175543207695520591546103799824137942041) (39560274031009146167578380986375297173798865747706719749926804783207117849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39560274031009146167578380986375297173798865747706719749926804783207117849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39560274031009146167578380986375297173798865747706719749926804783207117849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1938671474585947708535612514313175543207695520591546103799824137942041 : Int) * 39560274031009146167578380986375297173798865747706719749926804783207117849 = (1938671474585947708535612514313175543207695520591546103799824137942041 : Int) * 39560274031009146167578380986375297173798865747706719749926804783207117849 := rfl
  have hBridge19 : (q11EdgeS003G002082P04LogP2 * (q11EdgeS003G002082P04LogY ^ 2)) = q11EdgeS003G002082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P04LogY ^ 2) 2 q11EdgeS003G002082P04LogP2 q11EdgeS003G002082P04LogP3 q11EdgeS003G002082P04LogP2_exact hBridge19
theorem q11EdgeS003G002082P04LogP4_exact : (q11EdgeS003G002082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P04LogP4 := by
  have hBridge1 : q11EdgeS003G002082P04LogP4 = N3.frac (241734680083458029126359073013726925909388680728606514667085374492053249417364219544438671521) (134796636304557816659267021190452691304499889099654772776088842529466543994624309665376739158231201) := rfl
  have hBridge2 : q11EdgeS003G002082P04LogP3 = N3.frac (1938671474585947708535612514313175543207695520591546103799824137942041) (39560274031009146167578380986375297173798865747706719749926804783207117849) := rfl
  have hBridge3 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt4 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge8 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge10 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge9.trans hBridge8
  have hInt11 : (39560274031009146167578380986375297173798865747706719749926804783207117849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (134796636304557816659267021190452691304499889099654772776088842529466543994624309665376739158231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1938671474585947708535612514313175543207695520591546103799824137942041 : Int) * (124690894384303343438281 : Int) * (134796636304557816659267021190452691304499889099654772776088842529466543994624309665376739158231201 : Int) = (241734680083458029126359073013726925909388680728606514667085374492053249417364219544438671521 : Int) * 39560274031009146167578380986375297173798865747706719749926804783207117849 * 3407373674886530571733449 := rfl
  have hBridge15 : (q11EdgeS003G002082P04LogP3 * (q11EdgeS003G002082P04LogY ^ 2)) = N3.frac (241734680083458029126359073013726925909388680728606514667085374492053249417364219544438671521) (134796636304557816659267021190452691304499889099654772776088842529466543994624309665376739158231201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (134796636304557816659267021190452691304499889099654772776088842529466543994624309665376739158231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (134796636304557816659267021190452691304499889099654772776088842529466543994624309665376739158231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241734680083458029126359073013726925909388680728606514667085374492053249417364219544438671521 : Int) * 134796636304557816659267021190452691304499889099654772776088842529466543994624309665376739158231201 = (241734680083458029126359073013726925909388680728606514667085374492053249417364219544438671521 : Int) * 134796636304557816659267021190452691304499889099654772776088842529466543994624309665376739158231201 := rfl
  have hBridge19 : (q11EdgeS003G002082P04LogP3 * (q11EdgeS003G002082P04LogY ^ 2)) = q11EdgeS003G002082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P04LogY ^ 2) 3 q11EdgeS003G002082P04LogP3 q11EdgeS003G002082P04LogP4 q11EdgeS003G002082P04LogP3_exact hBridge19
theorem q11EdgeS003G002082P04LogP5_exact : (q11EdgeS003G002082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P04LogP5 := by
  have hBridge1 : q11EdgeS003G002082P04LogP5 = N3.frac (30142113463309822044299908694202114304599560989151153592918927416292748903963959361465792707531355804155320095895401) (459302510007404289746530505347143571301765501449864592783244779492349861423272315311574067704162379488628143931411287142249) := rfl
  have hBridge2 : q11EdgeS003G002082P04LogP4 = N3.frac (241734680083458029126359073013726925909388680728606514667085374492053249417364219544438671521) (134796636304557816659267021190452691304499889099654772776088842529466543994624309665376739158231201) := rfl
  have hBridge3 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt4 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge8 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge10 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge9.trans hBridge8
  have hInt11 : (134796636304557816659267021190452691304499889099654772776088842529466543994624309665376739158231201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (459302510007404289746530505347143571301765501449864592783244779492349861423272315311574067704162379488628143931411287142249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (241734680083458029126359073013726925909388680728606514667085374492053249417364219544438671521 : Int) * (124690894384303343438281 : Int) * (459302510007404289746530505347143571301765501449864592783244779492349861423272315311574067704162379488628143931411287142249 : Int) = (30142113463309822044299908694202114304599560989151153592918927416292748903963959361465792707531355804155320095895401 : Int) * 134796636304557816659267021190452691304499889099654772776088842529466543994624309665376739158231201 * 3407373674886530571733449 := rfl
  have hBridge15 : (q11EdgeS003G002082P04LogP4 * (q11EdgeS003G002082P04LogY ^ 2)) = N3.frac (30142113463309822044299908694202114304599560989151153592918927416292748903963959361465792707531355804155320095895401) (459302510007404289746530505347143571301765501449864592783244779492349861423272315311574067704162379488628143931411287142249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (459302510007404289746530505347143571301765501449864592783244779492349861423272315311574067704162379488628143931411287142249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (459302510007404289746530505347143571301765501449864592783244779492349861423272315311574067704162379488628143931411287142249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30142113463309822044299908694202114304599560989151153592918927416292748903963959361465792707531355804155320095895401 : Int) * 459302510007404289746530505347143571301765501449864592783244779492349861423272315311574067704162379488628143931411287142249 = (30142113463309822044299908694202114304599560989151153592918927416292748903963959361465792707531355804155320095895401 : Int) * 459302510007404289746530505347143571301765501449864592783244779492349861423272315311574067704162379488628143931411287142249 := rfl
  have hBridge19 : (q11EdgeS003G002082P04LogP4 * (q11EdgeS003G002082P04LogY ^ 2)) = q11EdgeS003G002082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P04LogY ^ 2) 4 q11EdgeS003G002082P04LogP4 q11EdgeS003G002082P04LogP5 q11EdgeS003G002082P04LogP4_exact hBridge19
theorem q11EdgeS003G002082P04LogP6_exact : (q11EdgeS003G002082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P04LogP6 := by
  have hBridge1 : q11EdgeS003G002082P04LogP6 = N3.frac (3758447086373252891930651306370875370505153099074110066629748377010014708466542733953976659626442878804126184122256238467175029574675245681) (1565015281408536638752468482637035039036602475463167932850517040525882211519606371178913577688955969634271541755696070994692992517238641337374386801) := rfl
  have hBridge2 : q11EdgeS003G002082P04LogP5 = N3.frac (30142113463309822044299908694202114304599560989151153592918927416292748903963959361465792707531355804155320095895401) (459302510007404289746530505347143571301765501449864592783244779492349861423272315311574067704162379488628143931411287142249) := rfl
  have hBridge3 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hInt4 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge8 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge10 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge9.trans hBridge8
  have hInt11 : (459302510007404289746530505347143571301765501449864592783244779492349861423272315311574067704162379488628143931411287142249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1565015281408536638752468482637035039036602475463167932850517040525882211519606371178913577688955969634271541755696070994692992517238641337374386801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30142113463309822044299908694202114304599560989151153592918927416292748903963959361465792707531355804155320095895401 : Int) * (124690894384303343438281 : Int) * (1565015281408536638752468482637035039036602475463167932850517040525882211519606371178913577688955969634271541755696070994692992517238641337374386801 : Int) = (3758447086373252891930651306370875370505153099074110066629748377010014708466542733953976659626442878804126184122256238467175029574675245681 : Int) * 459302510007404289746530505347143571301765501449864592783244779492349861423272315311574067704162379488628143931411287142249 * 3407373674886530571733449 := rfl
  have hBridge15 : (q11EdgeS003G002082P04LogP5 * (q11EdgeS003G002082P04LogY ^ 2)) = N3.frac (3758447086373252891930651306370875370505153099074110066629748377010014708466542733953976659626442878804126184122256238467175029574675245681) (1565015281408536638752468482637035039036602475463167932850517040525882211519606371178913577688955969634271541755696070994692992517238641337374386801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1565015281408536638752468482637035039036602475463167932850517040525882211519606371178913577688955969634271541755696070994692992517238641337374386801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1565015281408536638752468482637035039036602475463167932850517040525882211519606371178913577688955969634271541755696070994692992517238641337374386801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3758447086373252891930651306370875370505153099074110066629748377010014708466542733953976659626442878804126184122256238467175029574675245681 : Int) * 1565015281408536638752468482637035039036602475463167932850517040525882211519606371178913577688955969634271541755696070994692992517238641337374386801 = (3758447086373252891930651306370875370505153099074110066629748377010014708466542733953976659626442878804126184122256238467175029574675245681 : Int) * 1565015281408536638752468482637035039036602475463167932850517040525882211519606371178913577688955969634271541755696070994692992517238641337374386801 := rfl
  have hBridge19 : (q11EdgeS003G002082P04LogP5 * (q11EdgeS003G002082P04LogY ^ 2)) = q11EdgeS003G002082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P04LogY ^ 2) 5 q11EdgeS003G002082P04LogP5 q11EdgeS003G002082P04LogP6 q11EdgeS003G002082P04LogP5_exact hBridge19
def q11EdgeS003G002082P04LogPositive : QI := ⟨((1098333825583 : Rat) / 1099511627776), ((1098333827683 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082P04LogPositive_exact : logPos q11EdgeS003G002082P04LogArgument q11EdgeS003G002082P04LogK = q11EdgeS003G002082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G002082P04LogArgument q11EdgeS003G002082P04LogK q11EdgeS003G002082P04LogDown q11EdgeS003G002082P04LogUp q11EdgeS003G002082P04LogY q11EdgeS003G002082P04LogH0 q11EdgeS003G002082P04LogP6 q11EdgeS003G002082P04LogPositive
    q11EdgeS003G002082P04LogDown_exact q11EdgeS003G002082P04LogUp_exact q11EdgeS003G002082P04LogY_exact q11EdgeS003G002082P04LogH0_exact q11EdgeS003G002082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P04LogDown = N3.frac (746395649117) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G002082P04LogUp = N3.frac (373197824559) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G002082P04LogY = N3.frac (-353115978659) (1845907276893) := rfl
  have hBridge7 : q11EdgeS003G002082P04LogH0 = N3.frac (19893012997021134043856336241956804596137566562671231713189269340983324297020972394909546391025670614267077355485857123829132) (19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985) := rfl
  have hBridge8 : q11EdgeS003G002082P04LogP6 = N3.frac (3758447086373252891930651306370875370505153099074110066629748377010014708466542733953976659626442878804126184122256238467175029574675245681) (1565015281408536638752468482637035039036602475463167932850517040525882211519606371178913577688955969634271541755696070994692992517238641337374386801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (746395649117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746395649116 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G002082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1845907276893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1845907276892 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-353115978659 : Int) * 1 < (0 : Int) * 1845907276893 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353115978658 rfl
  have hBridge16 : q11EdgeS003G002082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G002082P04LogY) = N3.frac (353115978659) (1845907276893) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-353115978659) (1845907276893))
  have hInt18 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-353115978659 : Int) * (19893012997021134043856336241956804596137566562671231713189269340983324297020972394909546391025670614267077355485857123829132 : Int) * (36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605 : Int) = (-7024540752919324399602352398476747272169546068172406643667786041438470536541733865476307503648791173748696708386046080714370895674493988 : Int) * 1845907276893 * 19647940705872294616934916062072252772353302006466429802394360011617188516439982377217335118455835122569092823732593949973985 := rfl
  have hBridge22 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogH0) = N3.frac (-7024540752919324399602352398476747272169546068172406643667786041438470536541733865476307503648791173748696708386046080714370895674493988) (36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7024540752919324399602352398476747272169546068172406643667786041438470536541733865476307503648791173748696708386046080714370895674493988 : Int) * (36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605 : Int) = (-14049081505838648799204704796953494544339092136344813287335572082876941073083467730952615007297582347497393416772092161428741791348987976 : Int) * 1 * 36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogH0)) = N3.frac (-14049081505838648799204704796953494544339092136344813287335572082876941073083467730952615007297582347497393416772092161428741791348987976) (36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1565015281408536638752468482637035039036602475463167932850517040525882211519606371178913577688955969634271541755696070994692992517238641337374386801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2888873096400763956283588353466337000619480829636759167847257789504224557752625232102121760294004914067774578769981678681552943672045205790907858046279591489293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353115978659 : Int) * (3758447086373252891930651306370875370505153099074110066629748377010014708466542733953976659626442878804126184122256238467175029574675245681 : Int) * (2888873096400763956283588353466337000619480829636759167847257789504224557752625232102121760294004914067774578769981678681552943672045205790907858046279591489293 : Int) = (1327167721142758297895393900008428498070446359782181162947447295950808240024147810658403936828835110503880345073657738549504592615308717900747577921779 : Int) * 1845907276893 * 1565015281408536638752468482637035039036602475463167932850517040525882211519606371178913577688955969634271541755696070994692992517238641337374386801 := rfl
  have hBridge32 : ((-q11EdgeS003G002082P04LogY) * q11EdgeS003G002082P04LogP6) = N3.frac (1327167721142758297895393900008428498070446359782181162947447295950808240024147810658403936828835110503880345073657738549504592615308717900747577921779) (2888873096400763956283588353466337000619480829636759167847257789504224557752625232102121760294004914067774578769981678681552943672045205790907858046279591489293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1845907276893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-353115978659 : Int) * (-353115978659 : Int) * (3407373674886530571733449 : Int) = (124690894384303343438281 : Int) * 1845907276893 * 1845907276893 := rfl
  have hBridge37 : (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) = N3.frac (124690894384303343438281) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G002082P04LogY ^ 2) = (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogY) := pow_two q11EdgeS003G002082P04LogY
  have hBridge39 : (q11EdgeS003G002082P04LogY ^ 2) = N3.frac (124690894384303343438281) (3407373674886530571733449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3407373674886530571733449 - (124690894384303343438281 : Int) * 1) * (3407373674886530571733449 : Int) = (3282682780502227228295168 : Int) * 1 * 3407373674886530571733449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G002082P04LogY ^ 2)) = N3.frac (3282682780502227228295168) (3407373674886530571733449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2888873096400763956283588353466337000619480829636759167847257789504224557752625232102121760294004914067774578769981678681552943672045205790907858046279591489293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3407373674886530571733449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2783156434677432822409143146057919135831941865365735099815028783378376282287614942002326737368466937430832077495157746929547529069939783820245307534020995710976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3282682780502227228295168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1327167721142758297895393900008428498070446359782181162947447295950808240024147810658403936828835110503880345073657738549504592615308717900747577921779 : Int) * 3407373674886530571733449 * (2783156434677432822409143146057919135831941865365735099815028783378376282287614942002326737368466937430832077495157746929547529069939783820245307534020995710976 : Int) = (1327167721142758297895393900008428498070446359782181162947447295950808240024147810658403936828835110503880345073657738549504592615308717900747577921779 : Int) * 2888873096400763956283588353466337000619480829636759167847257789504224557752625232102121760294004914067774578769981678681552943672045205790907858046279591489293 * (3282682780502227228295168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G002082P04LogY) * q11EdgeS003G002082P04LogP6) / ((1 : Rat) - (q11EdgeS003G002082P04LogY ^ 2))) = N3.frac (1327167721142758297895393900008428498070446359782181162947447295950808240024147810658403936828835110503880345073657738549504592615308717900747577921779) (2783156434677432822409143146057919135831941865365735099815028783378376282287614942002326737368466937430832077495157746929547529069939783820245307534020995710976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2783156434677432822409143146057919135831941865365735099815028783378376282287614942002326737368466937430832077495157746929547529069939783820245307534020995710976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1391578217338716411204571573028959567915970932682867549907514391689188141143807471001163368684233468715416038747578873464773764534969891910122653767010497855488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1327167721142758297895393900008428498070446359782181162947447295950808240024147810658403936828835110503880345073657738549504592615308717900747577921779 : Int) * (1391578217338716411204571573028959567915970932682867549907514391689188141143807471001163368684233468715416038747578873464773764534969891910122653767010497855488 : Int) = (1327167721142758297895393900008428498070446359782181162947447295950808240024147810658403936828835110503880345073657738549504592615308717900747577921779 : Int) * 1 * 2783156434677432822409143146057919135831941865365735099815028783378376282287614942002326737368466937430832077495157746929547529069939783820245307534020995710976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G002082P04LogY) * q11EdgeS003G002082P04LogP6) / ((1 : Rat) - (q11EdgeS003G002082P04LogY ^ 2)))) = N3.frac (1327167721142758297895393900008428498070446359782181162947447295950808240024147810658403936828835110503880345073657738549504592615308717900747577921779) (1391578217338716411204571573028959567915970932682867549907514391689188141143807471001163368684233468715416038747578873464773764534969891910122653767010497855488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G002082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G002082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G002082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G002082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((373197824559 : Int) * 1099511627776 - (746395649117 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G002082P04LogUp - q11EdgeS003G002082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746395649117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (746395649117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (746395649117 : Int) = (1 : Int) * 1099511627776 * (746395649117 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G002082P04LogUp - q11EdgeS003G002082P04LogDown) / q11EdgeS003G002082P04LogDown) = N3.frac (1) (746395649117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1391578217338716411204571573028959567915970932682867549907514391689188141143807471001163368684233468715416038747578873464773764534969891910122653767010497855488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14049081505838648799204704796953494544339092136344813287335572082876941073083467730952615007297582347497393416772092161428741791348987976 : Int) * 1391578217338716411204571573028959567915970932682867549907514391689188141143807471001163368684233468715416038747578873464773764534969891910122653767010497855488 - (1327167721142758297895393900008428498070446359782181162947447295950808240024147810658403936828835110503880345073657738549504592615308717900747577921779 : Int) * 36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605) * (535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880 : Int) = (-207534051245859321753704397895693204035843049042184951619086689742652431625829190356831150957516153133571417222365054793132760564598826091740995761661006248934771 : Int) * 36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605 * 1391578217338716411204571573028959567915970932682867549907514391689188141143807471001163368684233468715416038747578873464773764534969891910122653767010497855488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P04LogY) * q11EdgeS003G002082P04LogP6) / ((1 : Rat) - (q11EdgeS003G002082P04LogY ^ 2))))) = N3.frac (-207534051245859321753704397895693204035843049042184951619086689742652431625829190356831150957516153133571417222365054793132760564598826091740995761661006248934771) (535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G002082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (51093827598133642035842900811781829228176957042971039458693794326814406808888042100472249693243969483893887988836084965127744612308827246226999444990066688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-207534051245859321753704397895693204035843049042184951619086689742652431625829190356831150957516153133571417222365054793132760564598826091740995761661006248934771 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880) * (51093827598133642035842900811781829228176957042971039458693794326814406808888042100472249693243969483893887988836084965127744612308827246226999444990066688000000000000000000000 : Int) = (51039095642033058205587692325185966473431259981350487902015209353571410489433597976961700485639896164635271894931445189572390866716252686718830520417740337037242279140110129917 : Int) * 535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P04LogY) * q11EdgeS003G002082P04LogP6) / ((1 : Rat) - (q11EdgeS003G002082P04LogY ^ 2))))) + ((q11EdgeS003G002082P04LogK : Rat) * L2.lo)) = N3.frac (51039095642033058205587692325185966473431259981350487902015209353571410489433597976961700485639896164635271894931445189572390866716252686718830520417740337037242279140110129917) (51093827598133642035842900811781829228176957042971039458693794326814406808888042100472249693243969483893887988836084965127744612308827246226999444990066688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1391578217338716411204571573028959567915970932682867549907514391689188141143807471001163368684233468715416038747578873464773764534969891910122653767010497855488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14049081505838648799204704796953494544339092136344813287335572082876941073083467730952615007297582347497393416772092161428741791348987976 : Int) * 1391578217338716411204571573028959567915970932682867549907514391689188141143807471001163368684233468715416038747578873464773764534969891910122653767010497855488 + (1327167721142758297895393900008428498070446359782181162947447295950808240024147810658403936828835110503880345073657738549504592615308717900747577921779 : Int) * 36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605) * (535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880 : Int) = (-207534050223940176473780508516239901029353105527941254586807194273118013743706845538237336750545121775368382134377189086416301881480289777953282978085371249164941 : Int) * 36268276724931855610559753470351319073628653542073280513757513180345776299534358432598159791343028198187701020501580542203765319541628605 * 1391578217338716411204571573028959567915970932682867549907514391689188141143807471001163368684233468715416038747578873464773764534969891910122653767010497855488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P04LogY) * q11EdgeS003G002082P04LogP6) / ((1 : Rat) - (q11EdgeS003G002082P04LogY ^ 2))))) = N3.frac (-207534050223940176473780508516239901029353105527941254586807194273118013743706845538237336750545121775368382134377189086416301881480289777953282978085371249164941) (535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746395649117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-207534050223940176473780508516239901029353105527941254586807194273118013743706845538237336750545121775368382134377189086416301881480289777953282978085371249164941 : Int) * 746395649117 + (1 : Int) * 535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880) * (535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880 : Int) = (-207534050223222383418168224218469131477644519139735039036289191739445973615883553873544043835105936751612911076324377391736073516421383625843503746791174554780301 : Int) * 535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880 * 746395649117 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P04LogY) * q11EdgeS003G002082P04LogP6) / ((1 : Rat) - (q11EdgeS003G002082P04LogY ^ 2))))) + ((q11EdgeS003G002082P04LogUp - q11EdgeS003G002082P04LogDown) / q11EdgeS003G002082P04LogDown)) = N3.frac (-207534050223222383418168224218469131477644519139735039036289191739445973615883553873544043835105936751612911076324377391736073516421383625843503746791174554780301) (535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G002082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (51093827598133642035842900811781829228176957042971039458693794326814406808888042100472249693243969483893887988836084965127744612308827246226999444990066688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-207534050223222383418168224218469131477644519139735039036289191739445973615883553873544043835105936751612911076324377391736073516421383625843503746791174554780301 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880) * (51093827598133642035842900811781829228176957042971039458693794326814406808888042100472249693243969483893887988836084965127744612308827246226999444990066688000000000000000000000 : Int) = (51039095739559316515582169492751778030707609050343313548424510693805429389673010529307718513049540113631758743755711353618445458659333417010709012159088461629571728164367607043 : Int) * 535757613675405818313760055616149433647648809082904006714393040800337434340365876335447896943429885455435174917817866283937899345963408385397221700299041674362880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P04LogY) * q11EdgeS003G002082P04LogP6) / ((1 : Rat) - (q11EdgeS003G002082P04LogY ^ 2))))) + ((q11EdgeS003G002082P04LogUp - q11EdgeS003G002082P04LogDown) / q11EdgeS003G002082P04LogDown)) + ((q11EdgeS003G002082P04LogK : Rat) * L2.hi)) = N3.frac (51039095739559316515582169492751778030707609050343313548424510693805429389673010529307718513049540113631758743755711353618445458659333417010709012159088461629571728164367607043) (51093827598133642035842900811781829228176957042971039458693794326814406808888042100472249693243969483893887988836084965127744612308827246226999444990066688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (51093827598133642035842900811781829228176957042971039458693794326814406808888042100472249693243969483893887988836084965127744612308827246226999444990066688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1098333825583 : Int) * 51093827598133642035842900811781829228176957042971039458693794326814406808888042100472249693243969483893887988836084965127744612308827246226999444990066688000000000000000000000 ≤ (51039095642033058205587692325185966473431259981350487902015209353571410489433597976961700485639896164635271894931445189572390866716252686718830520417740337037242279140110129917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50328225509043592580331584164965472243085266971337395902872678248569713359090991263844712356062988530386149049679494921531031900391318696421172618182640367430658516947505774592 rfl
  have hInt115 : (51039095642033058205587692325185966473431259981350487902015209353571410489433597976961700485639896164635271894931445189572390866716252686718830520417740337037242279140110129917 : Int) * 1099511627776 < ((1098333825583 : Int)+1) * 51093827598133642035842900811781829228176957042971039458693794326814406808888042100472249693243969483893887988836084965127744612308827246226999444990066688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765602089090049455511316646816356985091690071633643555821116078244693449797050836627537337180980953507738939156590043596712711917508549805826826807426320569341483052494225407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P04LogY) * q11EdgeS003G002082P04LogP6) / ((1 : Rat) - (q11EdgeS003G002082P04LogY ^ 2))))) + ((q11EdgeS003G002082P04LogK : Rat) * L2.lo))) = N3.frac (1098333825583) 1099511627776 := root129_rdn_cert (1098333825583 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (51093827598133642035842900811781829228176957042971039458693794326814406808888042100472249693243969483893887988836084965127744612308827246226999444990066688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1098333827683 : Int)-1) * 51093827598133642035842900811781829228176957042971039458693794326814406808888042100472249693243969483893887988836084965127744612308827246226999444990066688000000000000000000000 < (51039095739559316515582169492751778030707609050343313548424510693805429389673010529307718513049540113631758743755711353618445458659333417010709012159088461629571728164367607043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35639122351203359426434157182297944214336289124375898252202908037715673043067711281610809358687018693260982281694083736291239167565080913282786819229671155753212101494852026367 rfl
  have hInt119 : (51039095739559316515582169492751778030707609050343313548424510693805429389673010529307718513049540113631758743755711353618445458659333417010709012159088461629571728164367607043 : Int) * 1099511627776 ≤ (1098333827683 : Int) * 51093827598133642035842900811781829228176957042971039458693794326814406808888042100472249693243969483893887988836084965127744612308827246226999444990066688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15454705246930282609408743629483885013840667918595141206490886289098733765820330818861440334556950790632905707142001228836505444743746332944212625760395532246787898505147973632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P04LogY) * q11EdgeS003G002082P04LogP6) / ((1 : Rat) - (q11EdgeS003G002082P04LogY ^ 2))))) + ((q11EdgeS003G002082P04LogUp - q11EdgeS003G002082P04LogDown) / q11EdgeS003G002082P04LogDown)) + ((q11EdgeS003G002082P04LogK : Rat) * L2.hi))) = N3.frac (1098333827683) 1099511627776 := root129_rup_cert (1098333827683 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G002082P04LogPositive.lo = N3.frac (1098333825583) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G002082P04LogPositive.hi = N3.frac (1098333827683) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1098333825583 : Int) * 1099511627776 = (1098333825583 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G002082P04LogY) * q11EdgeS003G002082P04LogP6) / ((1 : Rat) - (q11EdgeS003G002082P04LogY ^ 2))))) + ((q11EdgeS003G002082P04LogK : Rat) * L2.lo))) = q11EdgeS003G002082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1098333827683 : Int) * 1099511627776 = (1098333827683 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G002082P04LogY * q11EdgeS003G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G002082P04LogY) * q11EdgeS003G002082P04LogP6) / ((1 : Rat) - (q11EdgeS003G002082P04LogY ^ 2))))) + ((q11EdgeS003G002082P04LogUp - q11EdgeS003G002082P04LogDown) / q11EdgeS003G002082P04LogDown)) + ((q11EdgeS003G002082P04LogK : Rat) * L2.hi))) = q11EdgeS003G002082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G002082P04LogValue : QI := ⟨((1098333825583 : Rat) / 1099511627776), ((1098333827683 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G002082P04LogValue_exact : logI q11EdgeS003G002082P04LogArgument = q11EdgeS003G002082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G002082P04LogArgument q11EdgeS003G002082P04LogK q11EdgeS003G002082P04LogPositive q11EdgeS003G002082P04LogValue q11EdgeS003G002082P04LogK_exact q11EdgeS003G002082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P04LogArgument = N3.frac (69095267473540869401536615108711106737326281) (25445971617497494354832848259288682025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25445971617497494354832848259288682025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25445971617497494354832848259288682024999999 rfl
  have hInt7 : (0 : Int) * 25445971617497494354832848259288682025000000 < (69095267473540869401536615108711106737326281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69095267473540869401536615108711106737326280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G002082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P04LogPositive.lo = N3.frac (1098333825583) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G002082P04LogPositive.hi = N3.frac (1098333827683) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G002082P04LogValue.lo = N3.frac (1098333825583) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G002082P04LogValue.hi = N3.frac (1098333827683) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1098333825583 : Int) * 1099511627776 = (1098333825583 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G002082P04LogPositive.lo = q11EdgeS003G002082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1098333827683 : Int) * 1099511627776 = (1098333827683 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G002082P04LogPositive.hi = q11EdgeS003G002082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G002082P04AtanMagnitude : Rat := ((8242031097024101594659 : Rat) / 1078976769550000000000)
def q11EdgeS003G002082P04AtanReduced : Rat := ((1078976769550000000000 : Rat) / 8242031097024101594659)
def q11EdgeS003G002082P04AtanRatio : Rat := ((-3926124018824101594659 : Rat) / 34047101157646406378636)
def q11EdgeS003G002082P04AtanDown : Rat := ((-7924351237 : Rat) / 68719476736)
def q11EdgeS003G002082P04AtanUp : Rat := ((-126789619791 : Rat) / 1099511627776)
def q11EdgeS003G002082P04AtanIndex : Nat := 1
theorem q11EdgeS003G002082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G002082P04AtanArgument = q11EdgeS003G002082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G002082P04AtanArgument = N3.frac (8242031097024101594659) (1078976769550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (0 : Int) * 1078976769550000000000 ≤ (8242031097024101594659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8242031097024101594659 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G002082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G002082P04AtanMagnitude = N3.frac (8242031097024101594659) (1078976769550000000000) := rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8242031097024101594659 : Int) * 1078976769550000000000 = (8242031097024101594659 : Int) * 1078976769550000000000 := rfl
  have hBridge11 : q11EdgeS003G002082P04AtanArgument = q11EdgeS003G002082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G002082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G002082P04AtanMagnitude = q11EdgeS003G002082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G002082P04AtanMagnitude = N3.frac (8242031097024101594659) (1078976769550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt5 : (1 : Int) * 1078976769550000000000 < (8242031097024101594659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7163054327474101594658 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G002082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1078976769550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8242031097024101594659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8242031097024101594659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1078976769550000000000 * (8242031097024101594659 : Int) = (1078976769550000000000 : Int) * 1 * (8242031097024101594659 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G002082P04AtanMagnitude) = N3.frac (1078976769550000000000) (8242031097024101594659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G002082P04AtanReduced = N3.frac (1078976769550000000000) (8242031097024101594659) := rfl
  have hInt14 : (8242031097024101594659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8242031097024101594659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1078976769550000000000 : Int) * 8242031097024101594659 = (1078976769550000000000 : Int) * 8242031097024101594659 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G002082P04AtanMagnitude) = q11EdgeS003G002082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G002082P04AtanIndex_exact : atIdx q11EdgeS003G002082P04AtanReduced = q11EdgeS003G002082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G002082P04AtanReduced = N3.frac (1078976769550000000000) (8242031097024101594659) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8242031097024101594659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8242031097024101594658 rfl
  have hInt12 : (1 : Int) * 8242031097024101594659 ≤ (1078976769550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 389783059375898405341 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G002082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8242031097024101594659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8242031097024101594658 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1078976769550000000000 : Int) * 8 < (3 : Int) * 8242031097024101594659 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16094279134672304783976 rfl
  have hBridge25 : q11EdgeS003G002082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G002082P04AtanIndex]
theorem q11EdgeS003G002082P04AtanRatio_exact : (q11EdgeS003G002082P04AtanReduced - (q11EdgeS003G002082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G002082P04AtanReduced * ((q11EdgeS003G002082P04AtanIndex : Rat) / 4)) = q11EdgeS003G002082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G002082P04AtanReduced = N3.frac (1078976769550000000000) (8242031097024101594659) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G002082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G002082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G002082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G002082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8242031097024101594659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32968124388096406378636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1078976769550000000000 : Int) * 4 - (1 : Int) * 8242031097024101594659) * (32968124388096406378636 : Int) = (-3926124018824101594659 : Int) * 8242031097024101594659 * 4 := rfl
  have hBridge16 : (q11EdgeS003G002082P04AtanReduced - ((q11EdgeS003G002082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3926124018824101594659) (32968124388096406378636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8242031097024101594659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8242031097024101594659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1078976769550000000000 : Int) * (1 : Int) * (8242031097024101594659 : Int) = (269744192387500000000 : Int) * 8242031097024101594659 * 4 := rfl
  have hBridge22 : (q11EdgeS003G002082P04AtanReduced * ((q11EdgeS003G002082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (269744192387500000000) (8242031097024101594659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8242031097024101594659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8242031097024101594659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8242031097024101594659 + (269744192387500000000 : Int) * 1) * (8242031097024101594659 : Int) = (8511775289411601594659 : Int) * 1 * 8242031097024101594659 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G002082P04AtanReduced * ((q11EdgeS003G002082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8511775289411601594659) (8242031097024101594659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32968124388096406378636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8242031097024101594659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34047101157646406378636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8511775289411601594659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3926124018824101594659 : Int) * 8242031097024101594659 * (34047101157646406378636 : Int) = (-3926124018824101594659 : Int) * 32968124388096406378636 * (8511775289411601594659 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G002082P04AtanReduced - ((q11EdgeS003G002082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P04AtanReduced * ((q11EdgeS003G002082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3926124018824101594659) (34047101157646406378636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G002082P04AtanRatio = N3.frac (-3926124018824101594659) (34047101157646406378636) := rfl
  have hInt35 : (34047101157646406378636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34047101157646406378636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3926124018824101594659 : Int) * 34047101157646406378636 = (-3926124018824101594659 : Int) * 34047101157646406378636 := rfl
  have hBridge38 : ((q11EdgeS003G002082P04AtanReduced - ((q11EdgeS003G002082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G002082P04AtanReduced * ((q11EdgeS003G002082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G002082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G002082P04AtanDown_exact : rdn q11EdgeS003G002082P04AtanRatio = q11EdgeS003G002082P04AtanDown := by
  have hBridge1 : q11EdgeS003G002082P04AtanRatio = N3.frac (-3926124018824101594659) (34047101157646406378636) := rfl
  have hInt2 : 0 < (34047101157646406378636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-126789619792 : Int) * 34047101157646406378636 ≤ (-3926124018824101594659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10012108558067593915328 rfl
  have hInt4 : (-3926124018824101594659 : Int) * 1099511627776 < ((-126789619792 : Int)+1) * 34047101157646406378636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24034992599578812463307 rfl
  have hBridge5 : (rdn q11EdgeS003G002082P04AtanRatio) = N3.frac (-126789619792) 1099511627776 := root129_rdn_cert (-126789619792 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126789619792 : Int) * 68719476736 = (-7924351237 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G002082P04AtanRatio) = q11EdgeS003G002082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G002082P04AtanUp_exact : rup q11EdgeS003G002082P04AtanRatio = q11EdgeS003G002082P04AtanUp := by
  have hBridge1 : q11EdgeS003G002082P04AtanRatio = N3.frac (-3926124018824101594659) (34047101157646406378636) := rfl
  have hInt2 : 0 < (34047101157646406378636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-126789619791 : Int)-1) * 34047101157646406378636 < (-3926124018824101594659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10012108558067593915327 rfl
  have hInt4 : (-3926124018824101594659 : Int) * 1099511627776 ≤ (-126789619791 : Int) * 34047101157646406378636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24034992599578812463308 rfl
  have hBridge5 : (rup q11EdgeS003G002082P04AtanRatio) = N3.frac (-126789619791) 1099511627776 := root129_rup_cert (-126789619791 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G002082P04AtanUp = N3.frac (-126789619791) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-126789619791 : Int) * 1099511627776 = (-126789619791 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G002082P04AtanRatio) = q11EdgeS003G002082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G002082P04AtanH0 : Rat := ((736537723623391566169285589253235873241355102831749509104588209669491438732470062200701673241567292422092355063 : Rat) / (315 * 2 ^ 360))
def q11EdgeS003G002082P04AtanH1 : Rat := ((51806229880016031234440980025641719796366137818362050956499418995377605570706422990757233 : Rat) / (315 * 2 ^ 288))
def q11EdgeS003G002082P04AtanH2 : Rat := ((6572301804578212411709976646692031178304564163922152932267441977063 : Rat) / (315 * 2 ^ 216))
def q11EdgeS003G002082P04AtanH3 : Rat := ((198653492538020668503089839013908981917808589 : Rat) / (63 * 2 ^ 144))
def q11EdgeS003G002082P04AtanH4 : Rat := ((4670988475347273316285 : Rat) / (9 * 2 ^ 72))
def q11EdgeS003G002082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G002082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G002082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G002082P04AtanP1 : Rat := ((62795342527343430169 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G002082P04AtanP2 : Rat := ((3943255043126386375922038938406979368561 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G002082P04AtanP3 : Rat := ((247618051105795822173641617746939928539651859608971417516809 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G002082P04AtanP4 : Rat := ((15549260335141679277458121153450082506868606404369097006467422262870310275210721 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G002082P04AtanP5 : Rat := ((976421128792056650406683291281963499253376806113901145013059076586995068831356775380530021423641849 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G002082P04AtanP6 : Rat := ((61314699233432511592352197907365352034181746252520108747656919905847809846804245967853502951972468548293707363797542481 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G002082P04AtanH6_exact : hsum (-q11EdgeS003G002082P04AtanDown ^ 2) 6 0 = q11EdgeS003G002082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge8 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (-62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G002082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G002082P04AtanH5_exact : hsum (-q11EdgeS003G002082P04AtanDown ^ 2) 5 1 = q11EdgeS003G002082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge8 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (-62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-62795342527343430169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH6)) = q11EdgeS003G002082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P04AtanDown ^ 2) 5 0 q11EdgeS003G002082P04AtanH6 q11EdgeS003G002082P04AtanH5 q11EdgeS003G002082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_402a80edb3621dc6 : q11EdgeS003G002082P04AtanH4 = N3.frac (4670988475347273316285) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanH4_exact : hsum (-q11EdgeS003G002082P04AtanDown ^ 2) 4 2 = q11EdgeS003G002082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge8 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (-62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P04AtanH4 = N3.frac (4670988475347273316285) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_402a80edb3621dc6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-62795342527343430169 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-5708667502485766379 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH5) = N3.frac (-5708667502485766379) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-5708667502485766379 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4670988475347273316285 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH5)) = N3.frac (4670988475347273316285) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4670988475347273316285 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4670988475347273316285 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH5)) = q11EdgeS003G002082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P04AtanDown ^ 2) 4 1 q11EdgeS003G002082P04AtanH5 q11EdgeS003G002082P04AtanH4 q11EdgeS003G002082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7432b4cb0b9dcd91 : q11EdgeS003G002082P04AtanH3 = N3.frac (198653492538020668503089839013908981917808589) (((63 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanH3_exact : hsum (-q11EdgeS003G002082P04AtanDown ^ 2) 3 3 = q11EdgeS003G002082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge8 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (-62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P04AtanH3 = N3.frac (198653492538020668503089839013908981917808589) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7432b4cb0b9dcd91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P04AtanH4 = N3.frac (4670988475347273316285) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_402a80edb3621dc6
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-62795342527343430169 : Int) * (4670988475347273316285 : Int) * (((9 * 2 ^ 144 : Nat) : Int) : Int) = (-293316321250705681533089348560895948002165 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH4) = N3.frac (-293316321250705681533089348560895948002165) (((9 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 144 : Nat) : Int) + (-293316321250705681533089348560895948002165 : Int) * 7) * (((63 * 2 ^ 144 : Nat) : Int) : Int) = (198653492538020668503089839013908981917808589 : Int) * 7 * ((9 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH4)) = N3.frac (198653492538020668503089839013908981917808589) (((63 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (198653492538020668503089839013908981917808589 : Int) * ((63 * 2 ^ 144 : Nat) : Int) = (198653492538020668503089839013908981917808589 : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH4)) = q11EdgeS003G002082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P04AtanDown ^ 2) 3 2 q11EdgeS003G002082P04AtanH4 q11EdgeS003G002082P04AtanH3 q11EdgeS003G002082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_651328a67c1674a3 : q11EdgeS003G002082P04AtanH2 = N3.frac (6572301804578212411709976646692031178304564163922152932267441977063) (((315 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanH2_exact : hsum (-q11EdgeS003G002082P04AtanDown ^ 2) 2 4 = q11EdgeS003G002082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge8 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (-62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P04AtanH2 = N3.frac (6572301804578212411709976646692031178304564163922152932267441977063) (((315 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_651328a67c1674a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P04AtanH3 = N3.frac (198653492538020668503089839013908981917808589) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7432b4cb0b9dcd91
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-62795342527343430169 : Int) * (198653492538020668503089839013908981917808589 : Int) * (((63 * 2 ^ 216 : Nat) : Int) : Int) = (-12474514108178070051771819475841211557165369262488215350829921541 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH3) = N3.frac (-12474514108178070051771819475841211557165369262488215350829921541) (((63 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 216 : Nat) : Int) + (-12474514108178070051771819475841211557165369262488215350829921541 : Int) * 5) * (((315 * 2 ^ 216 : Nat) : Int) : Int) = (6572301804578212411709976646692031178304564163922152932267441977063 : Int) * 5 * ((63 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH3)) = N3.frac (6572301804578212411709976646692031178304564163922152932267441977063) (((315 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (6572301804578212411709976646692031178304564163922152932267441977063 : Int) * ((315 * 2 ^ 216 : Nat) : Int) = (6572301804578212411709976646692031178304564163922152932267441977063 : Int) * ((315 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH3)) = q11EdgeS003G002082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P04AtanDown ^ 2) 2 3 q11EdgeS003G002082P04AtanH3 q11EdgeS003G002082P04AtanH2 q11EdgeS003G002082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58dd0791b11e9f46 : q11EdgeS003G002082P04AtanH1 = N3.frac (51806229880016031234440980025641719796366137818362050956499418995377605570706422990757233) (((315 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanH1_exact : hsum (-q11EdgeS003G002082P04AtanDown ^ 2) 1 5 = q11EdgeS003G002082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge8 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (-62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P04AtanH1 = N3.frac (51806229880016031234440980025641719796366137818362050956499418995377605570706422990757233) (((315 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_58dd0791b11e9f46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P04AtanH2 = N3.frac (6572301804578212411709976646692031178304564163922152932267441977063) (((315 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_651328a67c1674a3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-62795342527343430169 : Int) * (6572301804578212411709976646692031178304564163922152932267441977063 : Int) * (((315 * 2 ^ 288 : Nat) : Int) : Int) = (-412709943011566191874156029774468414181758015359459374749298578404141615609581440213647 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((315 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH2) = N3.frac (-412709943011566191874156029774468414181758015359459374749298578404141615609581440213647) (((315 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 288 : Nat) : Int) + (-412709943011566191874156029774468414181758015359459374749298578404141615609581440213647 : Int) * 3) * (((315 * 2 ^ 288 : Nat) : Int) : Int) = (51806229880016031234440980025641719796366137818362050956499418995377605570706422990757233 : Int) * 3 * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH2)) = N3.frac (51806229880016031234440980025641719796366137818362050956499418995377605570706422990757233) (((315 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (51806229880016031234440980025641719796366137818362050956499418995377605570706422990757233 : Int) * ((315 * 2 ^ 288 : Nat) : Int) = (51806229880016031234440980025641719796366137818362050956499418995377605570706422990757233 : Int) * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH2)) = q11EdgeS003G002082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P04AtanDown ^ 2) 1 4 q11EdgeS003G002082P04AtanH2 q11EdgeS003G002082P04AtanH1 q11EdgeS003G002082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2733470f32517a0e : q11EdgeS003G002082P04AtanH0 = N3.frac (736537723623391566169285589253235873241355102831749509104588209669491438732470062200701673241567292422092355063) (((315 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanH0_exact : hsum (-q11EdgeS003G002082P04AtanDown ^ 2) 0 6 = q11EdgeS003G002082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge8 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (-62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G002082P04AtanH0 = N3.frac (736537723623391566169285589253235873241355102831749509104588209669491438732470062200701673241567292422092355063) (((315 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2733470f32517a0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G002082P04AtanH1 = N3.frac (51806229880016031234440980025641719796366137818362050956499418995377605570706422990757233) (((315 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_58dd0791b11e9f46
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-62795342527343430169 : Int) * (51806229880016031234440980025641719796366137818362050956499418995377605570706422990757233 : Int) * (((315 * 2 ^ 360 : Nat) : Int) : Int) = (-3253189950365900615900798735405290381984900074371250168208446363154404178631597490363511249634849032967162377 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((315 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH1) = N3.frac (-3253189950365900615900798735405290381984900074371250168208446363154404178631597490363511249634849032967162377) (((315 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 360 : Nat) : Int) + (-3253189950365900615900798735405290381984900074371250168208446363154404178631597490363511249634849032967162377 : Int) * 1) * (((315 * 2 ^ 360 : Nat) : Int) : Int) = (736537723623391566169285589253235873241355102831749509104588209669491438732470062200701673241567292422092355063 : Int) * 1 * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH1)) = N3.frac (736537723623391566169285589253235873241355102831749509104588209669491438732470062200701673241567292422092355063) (((315 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (736537723623391566169285589253235873241355102831749509104588209669491438732470062200701673241567292422092355063 : Int) * ((315 * 2 ^ 360 : Nat) : Int) = (736537723623391566169285589253235873241355102831749509104588209669491438732470062200701673241567292422092355063 : Int) * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G002082P04AtanDown ^ 2)) * q11EdgeS003G002082P04AtanH1)) = q11EdgeS003G002082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G002082P04AtanDown ^ 2) 0 5 q11EdgeS003G002082P04AtanH1 q11EdgeS003G002082P04AtanH0 q11EdgeS003G002082P04AtanH1_exact hBridge33
theorem q11EdgeS003G002082P04AtanP0_exact : (q11EdgeS003G002082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G002082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G002082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G002082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_948d0fc534c43b95 : q11EdgeS003G002082P04AtanP1 = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanP1_exact : (q11EdgeS003G002082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G002082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G002082P04AtanP1 = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_948d0fc534c43b95
  have hBridge2 : q11EdgeS003G002082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge10 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (62795342527343430169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P04AtanP0 * (q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62795342527343430169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (62795342527343430169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P04AtanP0 * (q11EdgeS003G002082P04AtanDown ^ 2)) = q11EdgeS003G002082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P04AtanDown ^ 2) 0 q11EdgeS003G002082P04AtanP0 q11EdgeS003G002082P04AtanP1 q11EdgeS003G002082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_66b6a3d1b22d07ec : q11EdgeS003G002082P04AtanP2 = N3.frac (3943255043126386375922038938406979368561) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanP2_exact : (q11EdgeS003G002082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G002082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G002082P04AtanP2 = N3.frac (3943255043126386375922038938406979368561) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_66b6a3d1b22d07ec
  have hBridge2 : q11EdgeS003G002082P04AtanP1 = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_948d0fc534c43b95
  have hBridge3 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge10 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62795342527343430169 : Int) * (62795342527343430169 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (3943255043126386375922038938406979368561 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P04AtanP1 * (q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (3943255043126386375922038938406979368561) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3943255043126386375922038938406979368561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (3943255043126386375922038938406979368561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P04AtanP1 * (q11EdgeS003G002082P04AtanDown ^ 2)) = q11EdgeS003G002082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P04AtanDown ^ 2) 1 q11EdgeS003G002082P04AtanP1 q11EdgeS003G002082P04AtanP2 q11EdgeS003G002082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_13d94532c5606094 : q11EdgeS003G002082P04AtanP3 = N3.frac (247618051105795822173641617746939928539651859608971417516809) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanP3_exact : (q11EdgeS003G002082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G002082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G002082P04AtanP3 = N3.frac (247618051105795822173641617746939928539651859608971417516809) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_13d94532c5606094
  have hBridge2 : q11EdgeS003G002082P04AtanP2 = N3.frac (3943255043126386375922038938406979368561) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_66b6a3d1b22d07ec
  have hBridge3 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge10 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3943255043126386375922038938406979368561 : Int) * (62795342527343430169 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (247618051105795822173641617746939928539651859608971417516809 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P04AtanP2 * (q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (247618051105795822173641617746939928539651859608971417516809) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (247618051105795822173641617746939928539651859608971417516809 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (247618051105795822173641617746939928539651859608971417516809 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P04AtanP2 * (q11EdgeS003G002082P04AtanDown ^ 2)) = q11EdgeS003G002082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P04AtanDown ^ 2) 2 q11EdgeS003G002082P04AtanP2 q11EdgeS003G002082P04AtanP3 q11EdgeS003G002082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_948c5608fd574121 : q11EdgeS003G002082P04AtanP4 = N3.frac (15549260335141679277458121153450082506868606404369097006467422262870310275210721) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanP4_exact : (q11EdgeS003G002082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G002082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G002082P04AtanP4 = N3.frac (15549260335141679277458121153450082506868606404369097006467422262870310275210721) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_948c5608fd574121
  have hBridge2 : q11EdgeS003G002082P04AtanP3 = N3.frac (247618051105795822173641617746939928539651859608971417516809) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_13d94532c5606094
  have hBridge3 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge10 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (247618051105795822173641617746939928539651859608971417516809 : Int) * (62795342527343430169 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (15549260335141679277458121153450082506868606404369097006467422262870310275210721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P04AtanP3 * (q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (15549260335141679277458121153450082506868606404369097006467422262870310275210721) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15549260335141679277458121153450082506868606404369097006467422262870310275210721 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (15549260335141679277458121153450082506868606404369097006467422262870310275210721 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P04AtanP3 * (q11EdgeS003G002082P04AtanDown ^ 2)) = q11EdgeS003G002082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P04AtanDown ^ 2) 3 q11EdgeS003G002082P04AtanP3 q11EdgeS003G002082P04AtanP4 q11EdgeS003G002082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_565b127756b2bcad : q11EdgeS003G002082P04AtanP5 = N3.frac (976421128792056650406683291281963499253376806113901145013059076586995068831356775380530021423641849) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanP5_exact : (q11EdgeS003G002082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G002082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G002082P04AtanP5 = N3.frac (976421128792056650406683291281963499253376806113901145013059076586995068831356775380530021423641849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_565b127756b2bcad
  have hBridge2 : q11EdgeS003G002082P04AtanP4 = N3.frac (15549260335141679277458121153450082506868606404369097006467422262870310275210721) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_948c5608fd574121
  have hBridge3 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge10 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15549260335141679277458121153450082506868606404369097006467422262870310275210721 : Int) * (62795342527343430169 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (976421128792056650406683291281963499253376806113901145013059076586995068831356775380530021423641849 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P04AtanP4 * (q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (976421128792056650406683291281963499253376806113901145013059076586995068831356775380530021423641849) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (976421128792056650406683291281963499253376806113901145013059076586995068831356775380530021423641849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (976421128792056650406683291281963499253376806113901145013059076586995068831356775380530021423641849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P04AtanP4 * (q11EdgeS003G002082P04AtanDown ^ 2)) = q11EdgeS003G002082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P04AtanDown ^ 2) 4 q11EdgeS003G002082P04AtanP4 q11EdgeS003G002082P04AtanP5 q11EdgeS003G002082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_47e4cca82bfcc013 : q11EdgeS003G002082P04AtanP6 = N3.frac (61314699233432511592352197907365352034181746252520108747656919905847809846804245967853502951972468548293707363797542481) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanP6_exact : (q11EdgeS003G002082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G002082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G002082P04AtanP6 = N3.frac (61314699233432511592352197907365352034181746252520108747656919905847809846804245967853502951972468548293707363797542481) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_47e4cca82bfcc013
  have hBridge2 : q11EdgeS003G002082P04AtanP5 = N3.frac (976421128792056650406683291281963499253376806113901145013059076586995068831356775380530021423641849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_565b127756b2bcad
  have hBridge3 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7924351237 : Int) * (-7924351237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (62795342527343430169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G002082P04AtanDown ^ 2) = (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanDown) := pow_two q11EdgeS003G002082P04AtanDown
  have hBridge10 : (q11EdgeS003G002082P04AtanDown ^ 2) = N3.frac (62795342527343430169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (976421128792056650406683291281963499253376806113901145013059076586995068831356775380530021423641849 : Int) * (62795342527343430169 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (61314699233432511592352197907365352034181746252520108747656919905847809846804245967853502951972468548293707363797542481 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G002082P04AtanP5 * (q11EdgeS003G002082P04AtanDown ^ 2)) = N3.frac (61314699233432511592352197907365352034181746252520108747656919905847809846804245967853502951972468548293707363797542481) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61314699233432511592352197907365352034181746252520108747656919905847809846804245967853502951972468548293707363797542481 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (61314699233432511592352197907365352034181746252520108747656919905847809846804245967853502951972468548293707363797542481 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G002082P04AtanP5 * (q11EdgeS003G002082P04AtanDown ^ 2)) = q11EdgeS003G002082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G002082P04AtanDown ^ 2) 5 q11EdgeS003G002082P04AtanP5 q11EdgeS003G002082P04AtanP6 q11EdgeS003G002082P04AtanP5_exact hBridge19
def q11EdgeS003G002082P04AtanSeries : QI := ⟨((-358312329279683168395422278578891142078507959413848640085698880514331200724051179120360201751803717295346568848985719024881550620378877571622743 : Rat) / (4095 * 2 ^ 468)), ((-358312329276538543892054552025152230580578530826009692219847532257483644383909226096733436195786249831035540860788227427121609922909535666182313 : Rat) / (4095 * 2 ^ 468))⟩
def q11EdgeS003G002082P04AtanShifted : QI := ⟨((38744234826510314051999492437034841620005568568391350829270127425734960498952614668688785958008222354708108037342744814151977716634695659618686006873891274329 : Rat) / (390529632568359375 * 2 ^ 468)), ((38744234826810208814955129354443456921148346369132825031699261387840773574153221157407135124650664401433375526405062573607711175675189007445046736415832146343 : Rat) / (390529632568359375 * 2 ^ 468))⟩
def q11EdgeS003G002082P04AtanPositive : QI := ⟨((428788302675331310618009512933688328881182103324747206431815379101081574558748024001417192430801978591788939966381066428296791971631668335537715228502821437017 : Rat) / (390529632568359375 * 2 ^ 468)), ((428788302675631205382453352139092199290724621622139369918333593749194671362374981672957900539856602886524583631779815088238186693660991682682988054879350817191 : Rat) / (390529632568359375 * 2 ^ 468))⟩
def q11EdgeS003G002082P04AtanValue : QI := ⟨((395996001727 : Rat) / 274877906944), ((791992003455 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d8452a4e32935d41 : q11EdgeS003G002082P04AtanSeries.lo = N3.frac (-358312329279683168395422278578891142078507959413848640085698880514331200724051179120360201751803717295346568848985719024881550620378877571622743) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36893838f6ee373f : q11EdgeS003G002082P04AtanSeries.hi = N3.frac (-358312329276538543892054552025152230580578530826009692219847532257483644383909226096733436195786249831035540860788227427121609922909535666182313) (((4095 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanSeries_exact : atser q11EdgeS003G002082P04AtanRatio = q11EdgeS003G002082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G002082P04AtanRatio q11EdgeS003G002082P04AtanDown q11EdgeS003G002082P04AtanUp q11EdgeS003G002082P04AtanH0 q11EdgeS003G002082P04AtanP6 q11EdgeS003G002082P04AtanSeries
    q11EdgeS003G002082P04AtanDown_exact q11EdgeS003G002082P04AtanUp_exact q11EdgeS003G002082P04AtanH0_exact q11EdgeS003G002082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P04AtanDown = N3.frac (-7924351237) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G002082P04AtanUp = N3.frac (-126789619791) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G002082P04AtanH0 = N3.frac (736537723623391566169285589253235873241355102831749509104588209669491438732470062200701673241567292422092355063) (((315 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2733470f32517a0e
  have hBridge7 : q11EdgeS003G002082P04AtanP6 = N3.frac (61314699233432511592352197907365352034181746252520108747656919905847809846804245967853502951972468548293707363797542481) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_47e4cca82bfcc013
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7924351237 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7924351236 rfl
  have hBridge11 : q11EdgeS003G002082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-7924351237 : Int) * (736537723623391566169285589253235873241355102831749509104588209669491438732470062200701673241567292422092355063 : Int) * (((315 * 2 ^ 396 : Nat) : Int) : Int) = (-5836583621292187079508945610605153598372907508681036425347086341670049843680558849465597246619783573523748279971727262931 : Int) * 68719476736 * ((315 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanH0) = N3.frac (-5836583621292187079508945610605153598372907508681036425347086341670049843680558849465597246619783573523748279971727262931) (((315 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G002082P04AtanDown) = N3.frac (7924351237) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7924351237) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7924351237 : Int) * (61314699233432511592352197907365352034181746252520108747656919905847809846804245967853502951972468548293707363797542481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (485879212716733874992872979226899438803008587198977838121869634107515015493264007032212168352246182730614834187625064776872398997 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G002082P04AtanDown) * q11EdgeS003G002082P04AtanP6) = N3.frac (485879212716733874992872979226899438803008587198977838121869634107515015493264007032212168352246182730614834187625064776872398997) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (485879212716733874992872979226899438803008587198977838121869634107515015493264007032212168352246182730614834187625064776872398997 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (485879212716733874992872979226899438803008587198977838121869634107515015493264007032212168352246182730614834187625064776872398997 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G002082P04AtanDown) * q11EdgeS003G002082P04AtanP6) / (13 : Rat)) = N3.frac (485879212716733874992872979226899438803008587198977838121869634107515015493264007032212168352246182730614834187625064776872398997) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-5836583621292187079508945610605153598372907508681036425347086341670049843680558849465597246619783573523748279971727262931 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (485879212716733874992872979226899438803008587198977838121869634107515015493264007032212168352246182730614834187625064776872398997 : Int) * ((315 * 2 ^ 396 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (-358312329279683168395422278578891142078507959413848640085698880514331200724051179120360201751803717295346568848985719024881550620378877571622743 : Int) * ((315 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanH0) - (((-q11EdgeS003G002082P04AtanDown) * q11EdgeS003G002082P04AtanP6) / (13 : Rat))) = N3.frac (-358312329279683168395422278578891142078507959413848640085698880514331200724051179120360201751803717295346568848985719024881550620378877571622743) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-5836583621292187079508945610605153598372907508681036425347086341670049843680558849465597246619783573523748279971727262931 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (485879212716733874992872979226899438803008587198977838121869634107515015493264007032212168352246182730614834187625064776872398997 : Int) * ((315 * 2 ^ 396 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (-358312329279377064491410736237645632101595012767402744675763524476314422854563444660599445427373423629284653753865431679343346829569447960254633 : Int) * ((315 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanH0) + (((-q11EdgeS003G002082P04AtanDown) * q11EdgeS003G002082P04AtanP6) / (13 : Rat))) = N3.frac (-358312329279377064491410736237645632101595012767402744675763524476314422854563444660599445427373423629284653753865431679343346829569447960254633) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-126789619791 : Int) * 68719476736 - (-7924351237 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS003G002082P04AtanUp - q11EdgeS003G002082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-358312329279377064491410736237645632101595012767402744675763524476314422854563444660599445427373423629284653753865431679343346829569447960254633 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 468 : Nat) : Int)) * (((4095 * 2 ^ 468 : Nat) : Int) : Int) = (-358312329276538543892054552025152230580578530826009692219847532257483644383909226096733436195786249831035540860788227427121609922909535666182313 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanH0) + (((-q11EdgeS003G002082P04AtanDown) * q11EdgeS003G002082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P04AtanUp - q11EdgeS003G002082P04AtanDown)) = N3.frac (-358312329276538543892054552025152230580578530826009692219847532257483644383909226096733436195786249831035540860788227427121609922909535666182313) (((4095 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G002082P04AtanSeries.lo = N3.frac (-358312329279683168395422278578891142078507959413848640085698880514331200724051179120360201751803717295346568848985719024881550620378877571622743) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d8452a4e32935d41
  have hBridge53 : q11EdgeS003G002082P04AtanSeries.hi = N3.frac (-358312329276538543892054552025152230580578530826009692219847532257483644383909226096733436195786249831035540860788227427121609922909535666182313) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_36893838f6ee373f
  have hInt54 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-358312329279683168395422278578891142078507959413848640085698880514331200724051179120360201751803717295346568848985719024881550620378877571622743 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (-358312329279683168395422278578891142078507959413848640085698880514331200724051179120360201751803717295346568848985719024881550620378877571622743 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanH0) - (((-q11EdgeS003G002082P04AtanDown) * q11EdgeS003G002082P04AtanP6) / (13 : Rat))) = q11EdgeS003G002082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-358312329276538543892054552025152230580578530826009692219847532257483644383909226096733436195786249831035540860788227427121609922909535666182313 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) = (-358312329276538543892054552025152230580578530826009692219847532257483644383909226096733436195786249831035540860788227427121609922909535666182313 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G002082P04AtanDown * q11EdgeS003G002082P04AtanH0) + (((-q11EdgeS003G002082P04AtanDown) * q11EdgeS003G002082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G002082P04AtanUp - q11EdgeS003G002082P04AtanDown)) = q11EdgeS003G002082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_79d593373f67cc77 : q11EdgeS003G002082P04AtanShifted.lo = N3.frac (38744234826510314051999492437034841620005568568391350829270127425734960498952614668688785958008222354708108037342744814151977716634695659618686006873891274329) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33ae8c3ebf8add1e : q11EdgeS003G002082P04AtanShifted.hi = N3.frac (38744234826810208814955129354443456921148346369132825031699261387840773574153221157407135124650664401433375526405062573607711175675189007445046736415832146343) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanShifted_exact : atanS q11EdgeS003G002082P04AtanReduced = q11EdgeS003G002082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G002082P04AtanReduced q11EdgeS003G002082P04AtanRatio q11EdgeS003G002082P04AtanIndex q11EdgeS003G002082P04AtanSeries q11EdgeS003G002082P04AtanShifted
    q11EdgeS003G002082P04AtanIndex_exact q11EdgeS003G002082P04AtanRatio_exact q11EdgeS003G002082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G002082P04AtanSeries.lo = N3.frac (-358312329279683168395422278578891142078507959413848640085698880514331200724051179120360201751803717295346568848985719024881550620378877571622743) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d8452a4e32935d41
  have hBridge9 : q11EdgeS003G002082P04AtanSeries.hi = N3.frac (-358312329276538543892054552025152230580578530826009692219847532257483644383909226096733436195786249831035540860788227427121609922909535666182313) (((4095 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_36893838f6ee373f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) + (-358312329279683168395422278578891142078507959413848640085698880514331200724051179120360201751803717295346568848985719024881550620378877571622743 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) = (38744234826510314051999492437034841620005568568391350829270127425734960498952614668688785958008222354708108037342744814151977716634695659618686006873891274329 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G002082P04AtanSeries.lo) = N3.frac (38744234826510314051999492437034841620005568568391350829270127425734960498952614668688785958008222354708108037342744814151977716634695659618686006873891274329) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 468 : Nat) : Int) + (-358312329276538543892054552025152230580578530826009692219847532257483644383909226096733436195786249831035540860788227427121609922909535666182313 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) = (38744234826810208814955129354443456921148346369132825031699261387840773574153221157407135124650664401433375526405062573607711175675189007445046736415832146343 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G002082P04AtanSeries.hi) = N3.frac (38744234826810208814955129354443456921148346369132825031699261387840773574153221157407135124650664401433375526405062573607711175675189007445046736415832146343) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G002082P04AtanShifted.lo = N3.frac (38744234826510314051999492437034841620005568568391350829270127425734960498952614668688785958008222354708108037342744814151977716634695659618686006873891274329) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_79d593373f67cc77
  have hBridge21 : q11EdgeS003G002082P04AtanShifted.hi = N3.frac (38744234826810208814955129354443456921148346369132825031699261387840773574153221157407135124650664401433375526405062573607711175675189007445046736415832146343) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_33ae8c3ebf8add1e
  have hInt22 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (38744234826510314051999492437034841620005568568391350829270127425734960498952614668688785958008222354708108037342744814151977716634695659618686006873891274329 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) = (38744234826510314051999492437034841620005568568391350829270127425734960498952614668688785958008222354708108037342744814151977716634695659618686006873891274329 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G002082P04AtanSeries.lo) = q11EdgeS003G002082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (38744234826810208814955129354443456921148346369132825031699261387840773574153221157407135124650664401433375526405062573607711175675189007445046736415832146343 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) = (38744234826810208814955129354443456921148346369132825031699261387840773574153221157407135124650664401433375526405062573607711175675189007445046736415832146343 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G002082P04AtanSeries.hi) = q11EdgeS003G002082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G002082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c337047a97f9a275 : q11EdgeS003G002082P04AtanPositive.lo = N3.frac (428788302675331310618009512933688328881182103324747206431815379101081574558748024001417192430801978591788939966381066428296791971631668335537715228502821437017) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2fb514bf4b97999 : q11EdgeS003G002082P04AtanPositive.hi = N3.frac (428788302675631205382453352139092199290724621622139369918333593749194671362374981672957900539856602886524583631779815088238186693660991682682988054879350817191) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G002082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G002082P04AtanPositive_exact : atanP q11EdgeS003G002082P04AtanMagnitude = q11EdgeS003G002082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G002082P04AtanMagnitude q11EdgeS003G002082P04AtanReduced q11EdgeS003G002082P04AtanShifted q11EdgeS003G002082P04AtanPositive
    q11EdgeS003G002082P04AtanReduced_exact q11EdgeS003G002082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P04AtanMagnitude = N3.frac (8242031097024101594659) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (1 : Int) * 1078976769550000000000 < (8242031097024101594659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7163054327474101594658 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G002082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G002082P04AtanShifted.lo = N3.frac (38744234826510314051999492437034841620005568568391350829270127425734960498952614668688785958008222354708108037342744814151977716634695659618686006873891274329) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_79d593373f67cc77
  have hBridge24 : q11EdgeS003G002082P04AtanShifted.hi = N3.frac (38744234826810208814955129354443456921148346369132825031699261387840773574153221157407135124650664401433375526405062573607711175675189007445046736415832146343) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_33ae8c3ebf8add1e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) - (38744234826810208814955129354443456921148346369132825031699261387840773574153221157407135124650664401433375526405062573607711175675189007445046736415832146343 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) = (428788302675331310618009512933688328881182103324747206431815379101081574558748024001417192430801978591788939966381066428296791971631668335537715228502821437017 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P04AtanShifted.hi) = N3.frac (428788302675331310618009512933688328881182103324747206431815379101081574558748024001417192430801978591788939966381066428296791971631668335537715228502821437017) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) - (38744234826510314051999492437034841620005568568391350829270127425734960498952614668688785958008222354708108037342744814151977716634695659618686006873891274329 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) = (428788302675631205382453352139092199290724621622139369918333593749194671362374981672957900539856602886524583631779815088238186693660991682682988054879350817191 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P04AtanShifted.lo) = N3.frac (428788302675631205382453352139092199290724621622139369918333593749194671362374981672957900539856602886524583631779815088238186693660991682682988054879350817191) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G002082P04AtanPositive.lo = N3.frac (428788302675331310618009512933688328881182103324747206431815379101081574558748024001417192430801978591788939966381066428296791971631668335537715228502821437017) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c337047a97f9a275
  have hBridge46 : q11EdgeS003G002082P04AtanPositive.hi = N3.frac (428788302675631205382453352139092199290724621622139369918333593749194671362374981672957900539856602886524583631779815088238186693660991682682988054879350817191) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c2fb514bf4b97999
  have hInt47 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (428788302675331310618009512933688328881182103324747206431815379101081574558748024001417192430801978591788939966381066428296791971631668335537715228502821437017 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) = (428788302675331310618009512933688328881182103324747206431815379101081574558748024001417192430801978591788939966381066428296791971631668335537715228502821437017 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G002082P04AtanShifted.hi) = q11EdgeS003G002082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (428788302675631205382453352139092199290724621622139369918333593749194671362374981672957900539856602886524583631779815088238186693660991682682988054879350817191 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) = (428788302675631205382453352139092199290724621622139369918333593749194671362374981672957900539856602886524583631779815088238186693660991682682988054879350817191 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G002082P04AtanShifted.lo) = q11EdgeS003G002082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G002082P04AtanValue_exact : atanI q11EdgeS003G002082P04AtanArgument = q11EdgeS003G002082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G002082P04AtanArgument q11EdgeS003G002082P04AtanMagnitude q11EdgeS003G002082P04AtanPositive q11EdgeS003G002082P04AtanValue
    q11EdgeS003G002082P04AtanMagnitude_exact q11EdgeS003G002082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P04AtanArgument = N3.frac (8242031097024101594659) (1078976769550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1078976769550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1078976769549999999999 rfl
  have hInt7 : (0 : Int) * 1078976769550000000000 ≤ (8242031097024101594659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8242031097024101594659 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G002082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G002082P04AtanPositive.lo = N3.frac (428788302675331310618009512933688328881182103324747206431815379101081574558748024001417192430801978591788939966381066428296791971631668335537715228502821437017) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c337047a97f9a275
  have hBridge10 : q11EdgeS003G002082P04AtanPositive.hi = N3.frac (428788302675631205382453352139092199290724621622139369918333593749194671362374981672957900539856602886524583631779815088238186693660991682682988054879350817191) (((390529632568359375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c2fb514bf4b97999
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1583984006908 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) ≤ (428788302675331310618009512933688328881182103324747206431815379101081574558748024001417192430801978591788939966381066428296791971631668335537715228502821437017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 186190358771744172342026469297776155286084842353734641955658090315416787257200869710151801190495500459808590882333310470862377788258945275080989623229131784192 rfl
  have hInt13 : (428788302675331310618009512933688328881182103324747206431815379101081574558748024001417192430801978591788939966381066428296791971631668335537715228502821437017 : Int) * 1099511627776 < ((1583984006908 : Int)+1) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 111450098827306849337921630032361701531731294847722103729612146249055001225235579891923434076790679637323661715432689392920041578658756356919010376770868215807 rfl
  have hBridge14 : (rdn q11EdgeS003G002082P04AtanPositive.lo) = N3.frac (1583984006908) 1099511627776 := root129_rdn_cert (1583984006908 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1583984006910 : Int)-1) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) < (428788302675631205382453352139092199290724621622139369918333593749194671362374981672957900539856602886524583631779815088238186693660991682682988054879350817191 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 218287681787838882730494339454292355116190436040231514690585967251083848885139142942409448728112874512357565490228906189276317844880891715959036299832213897215 rfl
  have hInt17 : (428788302675631205382453352139092199290724621622139369918333593749194671362374981672957900539856602886524583631779815088238186693660991682682988054879350817191 : Int) * 1099511627776 ≤ (1583984006910 : Int) * ((390529632568359375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 79352775811212138949453759875845501701625701161225230994684269313387939597297306659665786539173305584774687107537093674506101522036809916040963700167786102784 rfl
  have hBridge18 : (rup q11EdgeS003G002082P04AtanPositive.hi) = N3.frac (1583984006910) 1099511627776 := root129_rup_cert (1583984006910 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G002082P04AtanValue.lo = N3.frac (395996001727) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G002082P04AtanValue.hi = N3.frac (791992003455) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1583984006908 : Int) * 274877906944 = (395996001727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G002082P04AtanPositive.lo) = q11EdgeS003G002082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1583984006910 : Int) * 549755813888 = (791992003455 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G002082P04AtanPositive.hi) = q11EdgeS003G002082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G002082P04 : EV := ⟨⟨((-560398916401 : Rat) / 1099511627776), ((-140099728671 : Rat) / 274877906944)⟩, ⟨((1098333825583 : Rat) / 2199023255552), ((1098333827683 : Rat) / 2199023255552)⟩, ⟨((395996001727 : Rat) / 274877906944), ((791992003455 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G002082P04AtU_exact : edge q11EdgeS003G002082P04U q11EdgeS003G002082Y = q11EdgeS003G002082P04 := by
  refine q11Edge082_exact q11EdgeS003G002082P04U q11EdgeS003G002082Y q11EdgeS003G002082P04LogArgument q11EdgeS003G002082P04AtanArgument q11EdgeS003G002082P04LogValue q11EdgeS003G002082P04AtanValue q11EdgeS003G002082P04
    q11EdgeS003G002082P04LogArgument_exact q11EdgeS003G002082P04AtanArgument_exact q11EdgeS003G002082P04LogValue_exact q11EdgeS003G002082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G002082P04U = N3.frac (8242031097024101594659) (5044400025523104205000) := rfl
  have hBridge5 : q11EdgeS003G002082Y = N3.frac (215795353910000000) (1008880005104620841) := rfl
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
  have hInt17 : 0 < (5044400025523104205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5044400025523104204999 rfl
  have hInt18 : (0 : Int) * 5044400025523104205000 ≤ (8242031097024101594659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8242031097024101594659 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G002082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008880005104620841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008880005104620840 rfl
  have hInt22 : (0 : Int) * 1008880005104620841 ≤ (215795353910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215795353910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G002082P04LogValue.lo = N3.frac (1098333825583) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G002082P04LogValue.hi = N3.frac (1098333827683) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1098333825583 : Int) * (2199023255552 : Int) = (1098333825583 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.lo) = N3.frac (1098333825583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1098333827683 : Int) * (2199023255552 : Int) = (1098333827683 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.hi) = N3.frac (1098333827683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G002082P04AtanValue.lo = N3.frac (395996001727) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G002082P04AtanValue.hi = N3.frac (791992003455) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1098333825583 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1100689429969 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1100689429969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8242031097024101594659 : Int) * (-1100689429969 : Int) * (11092752966432408500672040796160000 : Int) = (-9071916509970230116479558604935571 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9071916509970230116479558604935571) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2166553313756329785287507968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (215795353910000000 : Int) * (395996001727 : Int) * (2166553313756329785287507968 : Int) = (667610135465804189082578125 : Int) * 1008880005104620841 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G002082Y * q11EdgeS003G002082P04AtanValue.lo) = N3.frac (667610135465804189082578125) (2166553313756329785287507968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2166553313756329785287507968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9071916509970230116479558604935571 : Int) * 2166553313756329785287507968 + (667610135465804189082578125 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (-5653752616385312668376758604935571 : Int) * 11092752966432408500672040796160000 * 2166553313756329785287507968 := rfl
  have hBridge57 : ((q11EdgeS003G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P04AtanValue.lo)) = N3.frac (-5653752616385312668376758604935571) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1098333827683 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1100689427869 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1100689427869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5044400025523104205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8242031097024101594659 : Int) * (-1100689427869 : Int) * (11092752966432408500672040796160000 : Int) = (-9071916492661964812728945256151671 : Int) * 5044400025523104205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9071916492661964812728945256151671) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008880005104620841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (215795353910000000 : Int) * (791992003455 : Int) * (4333106627512659570575015936 : Int) = (1335220270933294279367578125 : Int) * 1008880005104620841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G002082Y * q11EdgeS003G002082P04AtanValue.hi) = N3.frac (1335220270933294279367578125) (4333106627512659570575015936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4333106627512659570575015936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11092752966432408500672040796160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9071916492661964812728945256151671 : Int) * 4333106627512659570575015936 + (1335220270933294279367578125 : Int) * 11092752966432408500672040796160000) * (11092752966432408500672040796160000 : Int) = (-5653752599072731457547945256151671 : Int) * 11092752966432408500672040796160000 * 4333106627512659570575015936 := rfl
  have hBridge77 : ((q11EdgeS003G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P04AtanValue.hi)) = N3.frac (-5653752599072731457547945256151671) (11092752966432408500672040796160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-560398916401 : Int) * 11092752966432408500672040796160000 ≤ (-5653752616385312668376758604935571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8066029359548809086004744006139904 rfl
  have hInt80 : (-5653752616385312668376758604935571 : Int) * 1099511627776 < ((-560398916401 : Int)+1) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3026723606883599414667296790020095 rfl
  have hBridge81 : (rdn ((q11EdgeS003G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P04AtanValue.lo))) = N3.frac (-560398916401) 1099511627776 := root129_rdn_cert (-560398916401 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11092752966432408500672040796160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-560398914684 : Int)-1) * 11092752966432408500672040796160000 < (-5653752599072731457547945256151671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8286287084117425136646256857186303 rfl
  have hInt84 : (-5653752599072731457547945256151671 : Int) * 1099511627776 ≤ (-560398914684 : Int) * 11092752966432408500672040796160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2806465882314983364025783938973696 rfl
  have hBridge85 : (rup ((q11EdgeS003G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P04AtanValue.hi))) = N3.frac (-560398914684) 1099511627776 := root129_rup_cert (-560398914684 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G002082P04.g.lo = N3.frac (-560398916401) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-560398916401 : Int) * 1099511627776 = (-560398916401 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P04AtanValue.lo))) = q11EdgeS003G002082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G002082P04.g.hi = N3.frac (-140099728671) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-560398914684 : Int) * 274877906944 = (-140099728671 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G002082Y * q11EdgeS003G002082P04AtanValue.hi))) = q11EdgeS003G002082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G002082P04.l.lo = N3.frac (1098333825583) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1098333825583 : Int) * 2199023255552 = (1098333825583 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.lo) = q11EdgeS003G002082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G002082P04.l.hi = N3.frac (1098333827683) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1098333827683 : Int) * 2199023255552 = (1098333827683 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G002082P04LogValue.hi) = q11EdgeS003G002082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G002082P04.a.lo = N3.frac (395996001727) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (395996001727 : Int) * 274877906944 = (395996001727 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G002082P04AtanValue.lo = q11EdgeS003G002082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G002082P04.a.hi = N3.frac (791992003455) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (791992003455 : Int) * 549755813888 = (791992003455 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G002082P04AtanValue.hi = q11EdgeS003G002082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G002082P04_exact : edge (q11EdgeS003G002082X - pinnedEdge 4) q11EdgeS003G002082Y = q11EdgeS003G002082P04 := by
  rw [q11EdgeS003G002082P04U_exact]
  exact q11EdgeS003G002082P04AtU_exact

end Li2Lean.P0.Q11Data
end
