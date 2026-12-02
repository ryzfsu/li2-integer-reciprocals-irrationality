/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G011.Edges08_08
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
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

private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G011082PE : List EV := [q11EdgeS005G011082P00, q11EdgeS005G011082P01, q11EdgeS005G011082P02, q11EdgeS005G011082P03, q11EdgeS005G011082P04, q11EdgeS005G011082P05, q11EdgeS005G011082P06, q11EdgeS005G011082P07, q11EdgeS005G011082P08]
def q11EdgeS005G011082FE : List EV := [q11EdgeS005G011082F00, q11EdgeS005G011082F01, q11EdgeS005G011082F02, q11EdgeS005G011082F03, q11EdgeS005G011082F04]
theorem q11EdgeS005G011082PE_exact : q11PEdges q11EdgeS005G011082X q11EdgeS005G011082Y = q11EdgeS005G011082PE := by
  change [edge (q11EdgeS005G011082X - pinnedEdge 0) q11EdgeS005G011082Y, edge (q11EdgeS005G011082X - pinnedEdge 1) q11EdgeS005G011082Y, edge (q11EdgeS005G011082X - pinnedEdge 2) q11EdgeS005G011082Y, edge (q11EdgeS005G011082X - pinnedEdge 3) q11EdgeS005G011082Y, edge (q11EdgeS005G011082X - pinnedEdge 4) q11EdgeS005G011082Y, edge (q11EdgeS005G011082X - pinnedEdge 5) q11EdgeS005G011082Y, edge (q11EdgeS005G011082X - pinnedEdge 6) q11EdgeS005G011082Y, edge (q11EdgeS005G011082X - pinnedEdge 7) q11EdgeS005G011082Y, edge (q11EdgeS005G011082X - pinnedEdge 8) q11EdgeS005G011082Y] = q11EdgeS005G011082PE
  rw [q11EdgeS005G011082P00_exact, q11EdgeS005G011082P01_exact, q11EdgeS005G011082P02_exact, q11EdgeS005G011082P03_exact, q11EdgeS005G011082P04_exact, q11EdgeS005G011082P05_exact, q11EdgeS005G011082P06_exact, q11EdgeS005G011082P07_exact, q11EdgeS005G011082P08_exact]
  rfl
theorem q11EdgeS005G011082FE_exact : q11FEdges q11EdgeS005G011082X q11EdgeS005G011082Y = q11EdgeS005G011082FE := by
  change [edge (q11EdgeS005G011082X + frequencyEdge 0) q11EdgeS005G011082Y, edge (q11EdgeS005G011082X + frequencyEdge 1) q11EdgeS005G011082Y, edge (q11EdgeS005G011082X + frequencyEdge 2) q11EdgeS005G011082Y, edge (q11EdgeS005G011082X + frequencyEdge 3) q11EdgeS005G011082Y, edge (q11EdgeS005G011082X + frequencyEdge 4) q11EdgeS005G011082Y] = q11EdgeS005G011082FE
  rw [q11EdgeS005G011082F00_exact, q11EdgeS005G011082F01_exact, q11EdgeS005G011082F02_exact, q11EdgeS005G011082F03_exact, q11EdgeS005G011082F04_exact]
  rfl
def q11EdgeS005G011082W : QI := ⟨((-1271466747690228231374975062918747617986829548244413 : Rat) / 303554488651337695148113920000000000000000000000000), ((-423822248990151018409881613509308108894031523342149 : Rat) / 101184829550445898382704640000000000000000000000000)⟩
def q11EdgeS005G011082D : QI := ⟨((634380761513605950514938886382861985692106971 : Rat) / 207226530919313199887779102720000000000000000), ((634380763017213427557663419606166892699422459 : Rat) / 207226530919313199887779102720000000000000000)⟩
theorem q11EdgeS005G011082WCore_exact : q11WIcore q11EdgeS005G011082X q11EdgeS005G011082PE q11EdgeS005G011082FE q11EdgeS005G011082E0 q11EdgeS005G011082E2 q11LiteralS005G011082FS48 = q11EdgeS005G011082W := by
  exact q11WICore082_exact q11EdgeS005G011082X q11EdgeS005G011082PE q11EdgeS005G011082FE q11EdgeS005G011082E0 q11EdgeS005G011082E2 q11LiteralS005G011082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G011082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G011082X = (Li2Lean.P0.Q11Data.N3.frac (685703863691710129849) (753885727751597005000)) := by unfold q11EdgeS005G011082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G011082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (125091770597) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (125091770601) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G011082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (22880054285) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (91520217145) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G011082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (31909598887) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (63819197829) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G011082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20490316233) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (20490316399) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G011082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10867209555) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (21734419115) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G011082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4587526003) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4587526007) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G011082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12096129249) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-12096129245) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G011082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14992770181) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-29985540355) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G011082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12666266199) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-25332532313) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G011082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (477012689143) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (119253172287) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G011082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (337107658913) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (674215317829) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G011082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2596230405179) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (649057601297) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G011082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2068477492865) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2068477492881) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G011082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2956570148471) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2956570148475) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G011082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26573352419) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (53146704839) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G011082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-147119519569) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-294239039133) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G011082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-192058141329) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-192058141251) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G011082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0019 : q11EdgeGlobals082L11 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L11 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0020 : q11EdgeGlobals082L2 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0021 : q11EdgeGlobals082MLC = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082MLC Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0022 : (2 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2)
      have hN3W0023 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0024 : (2 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2)
      have hN3W0025 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0026 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0027 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0028 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0029 : ((1 : Int) * (1)) * (2) = (1) * (1) * (2) := by decide +kernel
      have hN3W0030 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (2) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := Li2Lean.P0.Q11Data.N3.div hN3W0025 hN3W0028 hN3W0026 hN3W0027 hN3W0029
      have hN3W0031 : ((1 : Rat) / (2 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := by rw [hN3W0023, hN3W0024]; exact hN3W0030
      have hN3W0032 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((125091770597 : Int) * (549755813888) - (-25332532313) * (1099511627776)) * (1099511627776) = (175756835223) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (125091770597) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-25332532313) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (175756835223) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((125091770601 : Int) * (274877906944) - (-12666266199) * (1099511627776)) * (1099511627776) = (175756835397) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (125091770601) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-12666266199) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (175756835397) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (175756835223) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (175756835397) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((26573352419 : Int) * (1099511627776) - (-294239039133) * (137438953472)) * (1099511627776) = (506825858485) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (26573352419) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-294239039133) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (506825858485) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((53146704839 : Int) * (549755813888) - (-147119519569) * (274877906944)) * (549755813888) = (253412929247) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (53146704839) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-147119519569) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (253412929247) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082E0.g q11EdgeS005G011082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (506825858485) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (253412929247) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((175756835223 : Int) * (1099511627776) + (506825858485) * (1099511627776)) * (274877906944) = (170645673427) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (175756835223) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (506825858485) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (170645673427) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((175756835397 : Int) * (549755813888) + (253412929247) * (1099511627776)) * (1099511627776) = (682582693891) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (175756835397) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (253412929247) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (682582693891) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082E0.g q11EdgeS005G011082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (170645673427) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (682582693891) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (395253240431429290557440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((685703863691710129849 : Int) * (1257187716482548928405104471)) * (395253240431429290557440000000000000000000000000) = (862058474577842050906602281492862091109820454879) * (753885727751597005000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (685703863691710129849) (753885727751597005000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (862058474577842050906602281492862091109820454879) (395253240431429290557440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (49406655053928661319680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((685703863691710129849 : Int) * (157148464642155793327314923)) * (49406655053928661319680000000000000000000000000) = (107757309378346325015566035240372162146845436627) * (753885727751597005000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (685703863691710129849) (753885727751597005000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (107757309378346325015566035240372162146845436627) (49406655053928661319680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (753885727751597005000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (753885727751597005000) ≤ (685703863691710129849) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (685703863691710129849) (753885727751597005000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G011082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (862058474577842050906602281492862091109820454879) (395253240431429290557440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (107757309378346325015566035240372162146845436627) (49406655053928661319680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
      have hN3W0080 : (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1) (2)), (Li2Lean.P0.Q11Data.N3.frac (1) (2))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0031]; rfl
      have hN3W0081 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0082 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0083 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0084 : ((1 : Int) * (693147180559945309417)) * (2000000000000000000000) = (693147180559945309417) * (2) * (1000000000000000000000) := by decide +kernel
      have hN3W0085 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) * (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0081  hN3W0082 hN3W0083 hN3W0084
      have hN3W0086 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0087 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0088 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0089 : ((1 : Int) * (346573590279972654709)) * (1000000000000000000000) = (346573590279972654709) * (2) * (500000000000000000000) := by decide +kernel
      have hN3W0090 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) * (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0086  hN3W0087 hN3W0088 hN3W0089
      have hN3W0091 : (0 : Int) < 1 := by decide +kernel
      have hN3W0092 : (0 : Int) < (2) := by decide +kernel
      have hN3W0093 : (0 : Int) * (2) ≤ (1) * 1 := by decide +kernel
      have hN3W0094 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0091 hN3W0092 hN3W0093
      have hN3W0095 : (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0031, hN3W0020]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0094]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0085, hN3W0090]
      have hN3W0096 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0097 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0098 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0099 : ((1 : Int) * (2000000000000000000000) + (693147180559945309417) * (2)) * (2000000000000000000000) = (1693147180559945309417) * (2) * (2000000000000000000000) := by decide +kernel
      have hN3W0100 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) + (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0096  hN3W0097 hN3W0098 hN3W0099
      have hN3W0101 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0102 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0104 : ((1 : Int) * (1000000000000000000000) + (346573590279972654709) * (2)) * (1000000000000000000000) = (846573590279972654709) * (2) * (1000000000000000000000) := by decide +kernel
      have hN3W0105 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) + (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0101  hN3W0102 hN3W0103 hN3W0104
      have hN3W0106 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0080, hN3W0095]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0100, hN3W0105]
      have hN3W0107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((477012689143 : Int) * (274877906944) - (53146704839) * (1099511627776)) * (1099511627776) = (264425869787) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (477012689143) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (53146704839) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (264425869787) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((119253172287 : Int) * (137438953472) - (26573352419) * (274877906944)) * (274877906944) = (66106467449) * (274877906944) * (137438953472) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (119253172287) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (26573352419) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (66106467449) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F00.g q11EdgeS005G011082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (264425869787) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (66106467449) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (395253240431429290557440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (395253240431429290557440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((862058474577842050906602281492862091109820454879 : Int) * (1099511627776) + (264425869787) * (395253240431429290557440000000000000000000000000)) * (395253240431429290557440000000000000000000000000) = (957114478759094302496105182539138183639117329879) * (395253240431429290557440000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (862058474577842050906602281492862091109820454879) (395253240431429290557440000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (264425869787) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (957114478759094302496105182539138183639117329879) (395253240431429290557440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (49406655053928661319680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (49406655053928661319680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((107757309378346325015566035240372162146845436627 : Int) * (274877906944) + (66106467449) * (49406655053928661319680000000000000000000000000)) * (49406655053928661319680000000000000000000000000) = (119639309901407272283288734940966110511103249127) * (49406655053928661319680000000000000000000000000) * (274877906944) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (107757309378346325015566035240372162146845436627) (49406655053928661319680000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (66106467449) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (119639309901407272283288734940966110511103249127) (49406655053928661319680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G011082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F00.g q11EdgeS005G011082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (957114478759094302496105182539138183639117329879) (395253240431429290557440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (119639309901407272283288734940966110511103249127) (49406655053928661319680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (395253240431429290557440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (395253240431429290557440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((957114478759094302496105182539138183639117329879 : Int) * (2000000000000000000000) + (1693147180559945309417) * (395253240431429290557440000000000000000000000000)) * (395253240431429290557440000000000000000000000000) = (1291725433580922644840194548885109452244823569879) * (395253240431429290557440000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (957114478759094302496105182539138183639117329879) (395253240431429290557440000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1291725433580922644840194548885109452244823569879) (395253240431429290557440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (49406655053928661319680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (49406655053928661319680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((119639309901407272283288734940966110511103249127 : Int) * (1000000000000000000000) + (846573590279972654709) * (49406655053928661319680000000000000000000000000)) * (49406655053928661319680000000000000000000000000) = (161465679254135815076324609061739483417476369127) * (49406655053928661319680000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (119639309901407272283288734940966110511103249127) (49406655053928661319680000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (161465679254135815076324609061739483417476369127) (49406655053928661319680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G011082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F00.g q11EdgeS005G011082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1291725433580922644840194548885109452244823569879) (395253240431429290557440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (161465679254135815076324609061739483417476369127) (49406655053928661319680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
      have hN3W0140 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 0 0 = (28 : Nat) := by decide +kernel
      have hN3W0141 : (28 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (28) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (28)
      have hN3W0142 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0143 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0144 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0145 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0146 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0147 : ((28 : Int) * (1)) * (750000000000) = (7) * (1) * (3000000000000) := by decide +kernel
      have hN3W0148 : (Li2Lean.P0.Q11Data.N3.frac (28) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0143 hN3W0146 hN3W0144 hN3W0145 hN3W0147
      have hN3W0149 : ((28 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) := by rw [hN3W0141, hN3W0142]; exact hN3W0148
      have hN3W0150 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0151 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0152 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0153 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0154 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0155 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0156 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0157 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0152 hN3W0155 hN3W0153 hN3W0154 hN3W0156
      have hN3W0158 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0150, hN3W0151]; exact hN3W0157
      have hN3W0159 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0160 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0161 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0162 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0163 : ((7 : Int) * (8)) * (93750000000) = (7) * (750000000000) * (1) := by decide +kernel
      have hN3W0164 : (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0159 hN3W0162 hN3W0160 hN3W0161 hN3W0163
      have hN3W0165 : (Li2Lean.P0.Q11Data.q11RhoPQ 0) = (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0140]; change ((28 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0149, hN3W0158]; exact hN3W0164
      have hN3W0166 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((125091770597 : Int) * (1099511627776) - (91520217145) * (1099511627776)) * (274877906944) = (8392888363) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (125091770597) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (91520217145) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (8392888363) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((125091770601 : Int) * (274877906944) - (22880054285) * (1099511627776)) * (1099511627776) = (33571553461) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (125091770601) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (22880054285) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (33571553461) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8392888363) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (33571553461) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (8392888363)) * (25769803776000000000000) = (58750218541) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (8392888363) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (58750218541) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (33571553461)) * (103079215104000000000000) = (235000874227) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (33571553461) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (235000874227) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (58750218541) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (235000874227) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
      have hN3W0192 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 1 0 = (0 : Nat) := by decide +kernel
      have hN3W0193 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0194 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0195 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0196 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0197 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0198 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0199 : ((0 : Int) * (1)) * (1) = (0) * (1) * (3000000000000) := by decide +kernel
      have hN3W0200 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0195 hN3W0198 hN3W0196 hN3W0197 hN3W0199
      have hN3W0201 : ((0 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [hN3W0193, hN3W0194]; exact hN3W0200
      have hN3W0202 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0203 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0204 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0205 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0206 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0207 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0208 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0209 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0204 hN3W0207 hN3W0205 hN3W0206 hN3W0208
      have hN3W0210 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0202, hN3W0203]; exact hN3W0209
      have hN3W0211 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0212 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0213 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0214 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0215 : ((0 : Int) * (8)) * (1) = (0) * (1) * (1) := by decide +kernel
      have hN3W0216 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0211 hN3W0214 hN3W0212 hN3W0213 hN3W0215
      have hN3W0217 : (Li2Lean.P0.Q11Data.q11RhoPQ 1) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0192]; change ((0 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0201, hN3W0210]; exact hN3W0216
      have hN3W0218 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((22880054285 : Int) * (1099511627776) - (63819197829) * (274877906944)) * (1099511627776) = (27701019311) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (22880054285) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (63819197829) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (27701019311) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((91520217145 : Int) * (549755813888) - (31909598887) * (1099511627776)) * (1099511627776) = (27701019371) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (91520217145) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (31909598887) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (27701019371) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (27701019311) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (27701019371) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (27701019311)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (27701019311) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (27701019371)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (27701019371) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
      have hN3W0244 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 2 0 = (107702656325 : Nat) := by decide +kernel
      have hN3W0245 : (107702656325 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (107702656325) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (107702656325)
      have hN3W0246 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0247 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0248 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0249 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0250 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0251 : ((107702656325 : Int) * (1)) * (120000000000) = (4308106253) * (1) * (3000000000000) := by decide +kernel
      have hN3W0252 : (Li2Lean.P0.Q11Data.N3.frac (107702656325) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0247 hN3W0250 hN3W0248 hN3W0249 hN3W0251
      have hN3W0253 : ((107702656325 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) := by rw [hN3W0245, hN3W0246]; exact hN3W0252
      have hN3W0254 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0255 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0256 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0257 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0258 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0259 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0260 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0261 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0256 hN3W0259 hN3W0257 hN3W0258 hN3W0260
      have hN3W0262 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0254, hN3W0255]; exact hN3W0261
      have hN3W0263 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0264 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0265 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0266 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0267 : ((4308106253 : Int) * (8)) * (15000000000) = (4308106253) * (120000000000) * (1) := by decide +kernel
      have hN3W0268 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0263 hN3W0266 hN3W0264 hN3W0265 hN3W0267
      have hN3W0269 : (Li2Lean.P0.Q11Data.q11RhoPQ 2) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0244]; change ((107702656325 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0253, hN3W0262]; exact hN3W0268
      have hN3W0270 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((31909598887 : Int) * (549755813888) - (20490316399) * (549755813888)) * (68719476736) = (1427410311) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (31909598887) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (20490316399) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1427410311) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((63819197829 : Int) * (549755813888) - (20490316233) * (1099511627776)) * (1099511627776) = (22838565363) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (63819197829) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (20490316233) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (22838565363) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1427410311) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (22838565363) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (343597383680000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (1427410311)) * (343597383680000000000) = (2049811762138591561) * (15000000000) * (68719476736) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1427410311) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (2049811762138591561) (343597383680000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (22838565363)) * (5497558138880000000000) = (32796988749963171613) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (22838565363) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (32796988749963171613) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2049811762138591561) (343597383680000000000)), (Li2Lean.P0.Q11Data.N3.frac (32796988749963171613) (5497558138880000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
      have hN3W0296 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 3 0 = (206939134529 : Nat) := by decide +kernel
      have hN3W0297 : (206939134529 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (206939134529)
      have hN3W0298 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0299 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0300 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0301 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0302 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0303 : ((206939134529 : Int) * (1)) * (3000000000000) = (206939134529) * (1) * (3000000000000) := by decide +kernel
      have hN3W0304 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0299 hN3W0302 hN3W0300 hN3W0301 hN3W0303
      have hN3W0305 : ((206939134529 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) := by rw [hN3W0297, hN3W0298]; exact hN3W0304
      have hN3W0306 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0307 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0308 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0309 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0310 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0311 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0312 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0313 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0308 hN3W0311 hN3W0309 hN3W0310 hN3W0312
      have hN3W0314 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0306, hN3W0307]; exact hN3W0313
      have hN3W0315 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0316 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0317 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0318 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0319 : ((206939134529 : Int) * (8)) * (375000000000) = (206939134529) * (3000000000000) * (1) := by decide +kernel
      have hN3W0320 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0315 hN3W0318 hN3W0316 hN3W0317 hN3W0319
      have hN3W0321 : (Li2Lean.P0.Q11Data.q11RhoPQ 3) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0296]; change ((206939134529 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0305, hN3W0314]; exact hN3W0320
      have hN3W0322 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((20490316233 : Int) * (1099511627776) - (21734419115) * (549755813888)) * (1099511627776) = (19246213351) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (20490316233) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (21734419115) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (19246213351) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((20490316399 : Int) * (549755813888) - (10867209555) * (549755813888)) * (137438953472) = (2405776711) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (20490316399) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (10867209555) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (2405776711) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19246213351) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2405776711) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (19246213351)) * (412316860416000000000000) = (3982794733816424896679) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (19246213351) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3982794733816424896679) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (2405776711)) * (51539607552000000000000) = (497849350444364154119) * (375000000000) * (137438953472) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (2405776711) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (497849350444364154119) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3982794733816424896679) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (497849350444364154119) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
      have hN3W0348 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 4 0 = (260854191850 : Nat) := by decide +kernel
      have hN3W0349 : (260854191850 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (260854191850) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (260854191850)
      have hN3W0350 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0351 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0352 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0353 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0354 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0355 : ((260854191850 : Int) * (1)) * (60000000000) = (5217083837) * (1) * (3000000000000) := by decide +kernel
      have hN3W0356 : (Li2Lean.P0.Q11Data.N3.frac (260854191850) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0351 hN3W0354 hN3W0352 hN3W0353 hN3W0355
      have hN3W0357 : ((260854191850 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) := by rw [hN3W0349, hN3W0350]; exact hN3W0356
      have hN3W0358 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0359 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0360 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0361 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0362 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0363 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0364 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0365 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0360 hN3W0363 hN3W0361 hN3W0362 hN3W0364
      have hN3W0366 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0358, hN3W0359]; exact hN3W0365
      have hN3W0367 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0368 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0369 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0370 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0371 : ((5217083837 : Int) * (8)) * (7500000000) = (5217083837) * (60000000000) * (1) := by decide +kernel
      have hN3W0372 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0367 hN3W0370 hN3W0368 hN3W0369 hN3W0371
      have hN3W0373 : (Li2Lean.P0.Q11Data.q11RhoPQ 4) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0348]; change ((260854191850 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0357, hN3W0366]; exact hN3W0372
      have hN3W0374 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((10867209555 : Int) * (1099511627776) - (4587526007) * (549755813888)) * (1099511627776) = (17146893103) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (10867209555) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (4587526007) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17146893103) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((21734419115 : Int) * (1099511627776) - (4587526003) * (1099511627776)) * (137438953472) = (2143361639) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (21734419115) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (4587526003) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2143361639) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P04.g q11EdgeS005G011082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17146893103) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2143361639) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (17146893103)) * (8246337208320000000000) = (89456778862428076211) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (17146893103) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (89456778862428076211) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (2143361639)) * (1030792151040000000000) = (11182097363672728843) * (7500000000) * (137438953472) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (2143361639) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (11182097363672728843) (1030792151040000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P04.g q11EdgeS005G011082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (89456778862428076211) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (11182097363672728843) (1030792151040000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
      have hN3W0400 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 5 0 = (321658806124 : Nat) := by decide +kernel
      have hN3W0401 : (321658806124 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (321658806124) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (321658806124)
      have hN3W0402 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0403 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0404 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0405 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0406 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0407 : ((321658806124 : Int) * (1)) * (750000000000) = (80414701531) * (1) * (3000000000000) := by decide +kernel
      have hN3W0408 : (Li2Lean.P0.Q11Data.N3.frac (321658806124) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0403 hN3W0406 hN3W0404 hN3W0405 hN3W0407
      have hN3W0409 : ((321658806124 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) := by rw [hN3W0401, hN3W0402]; exact hN3W0408
      have hN3W0410 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0411 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0412 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0413 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0414 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0415 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0416 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0417 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0412 hN3W0415 hN3W0413 hN3W0414 hN3W0416
      have hN3W0418 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0410, hN3W0411]; exact hN3W0417
      have hN3W0419 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0420 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0421 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0422 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0423 : ((80414701531 : Int) * (8)) * (93750000000) = (80414701531) * (750000000000) * (1) := by decide +kernel
      have hN3W0424 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0419 hN3W0422 hN3W0420 hN3W0421 hN3W0423
      have hN3W0425 : (Li2Lean.P0.Q11Data.q11RhoPQ 5) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0400]; change ((321658806124 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0409, hN3W0418]; exact hN3W0424
      have hN3W0426 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0427 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((4587526003 : Int) * (1099511627776) - (-12096129245) * (1099511627776)) * (68719476736) = (1042728453) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (4587526003) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-12096129245) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1042728453) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((4587526007 : Int) * (1099511627776) - (-12096129249) * (1099511627776)) * (137438953472) = (2085456907) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (4587526007) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-12096129249) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2085456907) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P05.g q11EdgeS005G011082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1042728453) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (2085456907) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (2147483648000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (1042728453)) * (2147483648000000000000) = (27950232441958787181) * (93750000000) * (68719476736) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (1042728453) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (27950232441958787181) (2147483648000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (2085456907)) * (12884901888000000000000) = (167701394732167424617) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2085456907) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (167701394732167424617) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P05.g q11EdgeS005G011082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (27950232441958787181) (2147483648000000000000)), (Li2Lean.P0.Q11Data.N3.frac (167701394732167424617) (12884901888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
      have hN3W0452 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 6 0 = (374999999996 : Nat) := by decide +kernel
      have hN3W0453 : (374999999996 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (374999999996)
      have hN3W0454 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0455 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0456 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0457 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0458 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0459 : ((374999999996 : Int) * (1)) * (750000000000) = (93749999999) * (1) * (3000000000000) := by decide +kernel
      have hN3W0460 : (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0455 hN3W0458 hN3W0456 hN3W0457 hN3W0459
      have hN3W0461 : ((374999999996 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := by rw [hN3W0453, hN3W0454]; exact hN3W0460
      have hN3W0462 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0463 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0464 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0465 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0466 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0467 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0468 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0469 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0464 hN3W0467 hN3W0465 hN3W0466 hN3W0468
      have hN3W0470 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0462, hN3W0463]; exact hN3W0469
      have hN3W0471 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0472 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0473 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0474 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0475 : ((93749999999 : Int) * (8)) * (93750000000) = (93749999999) * (750000000000) * (1) := by decide +kernel
      have hN3W0476 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0471 hN3W0474 hN3W0472 hN3W0473 hN3W0475
      have hN3W0477 : (Li2Lean.P0.Q11Data.q11RhoPQ 6) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0452]; change ((374999999996 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0461, hN3W0470]; exact hN3W0476
      have hN3W0478 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((-12096129249 : Int) * (1099511627776) - (-29985540355) * (1099511627776)) * (549755813888) = (8944705553) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (-12096129249) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-29985540355) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (8944705553) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((-12096129245 : Int) * (549755813888) - (-14992770181) * (1099511627776)) * (1099511627776) = (17889411117) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (-12096129245) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-14992770181) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (17889411117) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P06.g q11EdgeS005G011082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8944705553) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (17889411117) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (8944705553)) * (51539607552000000000000) = (838566145584805294447) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (8944705553) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (838566145584805294447) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (17889411117)) * (34359738368000000000000) = (559044097400286862961) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (17889411117) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (559044097400286862961) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P06.g q11EdgeS005G011082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (838566145584805294447) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (559044097400286862961) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
      have hN3W0504 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 7 0 = (374999999996 : Nat) := by decide +kernel
      have hN3W0505 : (374999999996 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (374999999996)
      have hN3W0506 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0507 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0508 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0509 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0510 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0511 : ((374999999996 : Int) * (1)) * (750000000000) = (93749999999) * (1) * (3000000000000) := by decide +kernel
      have hN3W0512 : (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0507 hN3W0510 hN3W0508 hN3W0509 hN3W0511
      have hN3W0513 : ((374999999996 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := by rw [hN3W0505, hN3W0506]; exact hN3W0512
      have hN3W0514 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0515 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0516 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0517 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0518 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0519 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0520 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0521 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0516 hN3W0519 hN3W0517 hN3W0518 hN3W0520
      have hN3W0522 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0514, hN3W0515]; exact hN3W0521
      have hN3W0523 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0524 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0525 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0526 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0527 : ((93749999999 : Int) * (8)) * (93750000000) = (93749999999) * (750000000000) * (1) := by decide +kernel
      have hN3W0528 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0523 hN3W0526 hN3W0524 hN3W0525 hN3W0527
      have hN3W0529 : (Li2Lean.P0.Q11Data.q11RhoPQ 7) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0504]; change ((374999999996 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0513, hN3W0522]; exact hN3W0528
      have hN3W0530 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((-14992770181 : Int) * (549755813888) - (-25332532313) * (549755813888)) * (137438953472) = (2584940533) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-14992770181) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-25332532313) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (2584940533) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-29985540355 : Int) * (274877906944) - (-12666266199) * (1099511627776)) * (1099511627776) = (20679524441) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-29985540355) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-12666266199) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (20679524441) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P07.g q11EdgeS005G011082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2584940533) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (20679524441) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (2584940533)) * (12884901888000000000000) = (242338174966165059467) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2584940533) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (242338174966165059467) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (20679524441)) * (103079215104000000000000) = (1938705416323070475559) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (20679524441) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1938705416323070475559) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P07.g q11EdgeS005G011082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (242338174966165059467) (12884901888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1938705416323070475559) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
      have hN3W0556 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 0 0 = (2334546252656 : Nat) := by decide +kernel
      have hN3W0557 : (2334546252656 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2334546252656) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2334546252656)
      have hN3W0558 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0559 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0560 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0561 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0562 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0563 : ((2334546252656 : Int) * (1)) * (187500000000) = (145909140791) * (1) * (3000000000000) := by decide +kernel
      have hN3W0564 : (Li2Lean.P0.Q11Data.N3.frac (2334546252656) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0559 hN3W0562 hN3W0560 hN3W0561 hN3W0563
      have hN3W0565 : ((2334546252656 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [hN3W0557, hN3W0558]; exact hN3W0564
      have hN3W0566 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0567 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0568 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0569 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0570 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0571 : ((145909140791 : Int) * (1)) * (187500000000) = (145909140791) * (187500000000) * (1) := by decide +kernel
      have hN3W0572 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0567 hN3W0570 hN3W0568 hN3W0569 hN3W0571
      have hN3W0573 : (Li2Lean.P0.Q11Data.q11RhoFQ 0) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0556]; change ((2334546252656 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0565, hN3W0566]; exact hN3W0572
      have hN3W0574 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((337107658913 : Int) * (274877906944) - (119253172287) * (274877906944)) * (137438953472) = (108927243313) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (337107658913) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (119253172287) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (108927243313) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((674215317829 : Int) * (1099511627776) - (477012689143) * (549755813888)) * (1099511627776) = (871417946515) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (674215317829) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (477012689143) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (871417946515) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F01.g q11EdgeS005G011082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (108927243313) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (871417946515) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (108927243313)) * (25769803776000000000000) = (15893480480532030280583) * (187500000000) * (137438953472) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (108927243313) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (15893480480532030280583) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (871417946515)) * (41231686041600000000000) = (25429568769172248558673) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (871417946515) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (25429568769172248558673) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F01.g q11EdgeS005G011082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15893480480532030280583) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (25429568769172248558673) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
      have hN3W0600 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 1 0 = (652078675810 : Nat) := by decide +kernel
      have hN3W0601 : (652078675810 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (652078675810) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (652078675810)
      have hN3W0602 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0603 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0604 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0605 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0606 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0607 : ((652078675810 : Int) * (1)) * (300000000000) = (65207867581) * (1) * (3000000000000) := by decide +kernel
      have hN3W0608 : (Li2Lean.P0.Q11Data.N3.frac (652078675810) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0603 hN3W0606 hN3W0604 hN3W0605 hN3W0607
      have hN3W0609 : ((652078675810 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [hN3W0601, hN3W0602]; exact hN3W0608
      have hN3W0610 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0611 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0612 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0613 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0614 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0615 : ((65207867581 : Int) * (1)) * (300000000000) = (65207867581) * (300000000000) * (1) := by decide +kernel
      have hN3W0616 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0611 hN3W0614 hN3W0612 hN3W0613 hN3W0615
      have hN3W0617 : (Li2Lean.P0.Q11Data.q11RhoFQ 1) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0600]; change ((652078675810 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0609, hN3W0610]; exact hN3W0616
      have hN3W0618 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0619 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((2596230405179 : Int) * (549755813888) - (674215317829) * (1099511627776)) * (1099511627776) = (1247799769521) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (2596230405179) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (674215317829) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1247799769521) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((649057601297 : Int) * (274877906944) - (337107658913) * (274877906944)) * (17179869184) = (19496871399) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (649057601297) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (337107658913) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (19496871399) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F02.g q11EdgeS005G011082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1247799769521) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (19496871399) (17179869184))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (1247799769521)) * (109951162777600000000000) = (27122120712842562599567) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1247799769521) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (27122120712842562599567) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (19496871399)) * (1717986918400000000000) = (423783136143259405273) * (300000000000) * (17179869184) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (19496871399) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (423783136143259405273) (1717986918400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F02.g q11EdgeS005G011082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (27122120712842562599567) (109951162777600000000000)), (Li2Lean.P0.Q11Data.N3.frac (423783136143259405273) (1717986918400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
      have hN3W0644 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 2 0 = (13375071534 : Nat) := by decide +kernel
      have hN3W0645 : (13375071534 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (13375071534) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (13375071534)
      have hN3W0646 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0647 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0648 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0649 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0650 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0651 : ((13375071534 : Int) * (1)) * (500000000000) = (2229178589) * (1) * (3000000000000) := by decide +kernel
      have hN3W0652 : (Li2Lean.P0.Q11Data.N3.frac (13375071534) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0647 hN3W0650 hN3W0648 hN3W0649 hN3W0651
      have hN3W0653 : ((13375071534 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [hN3W0645, hN3W0646]; exact hN3W0652
      have hN3W0654 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0655 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0656 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0657 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0658 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0659 : ((2229178589 : Int) * (1)) * (500000000000) = (2229178589) * (500000000000) * (1) := by decide +kernel
      have hN3W0660 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0655 hN3W0658 hN3W0656 hN3W0657 hN3W0659
      have hN3W0661 : (Li2Lean.P0.Q11Data.q11RhoFQ 2) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0644]; change ((13375071534 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0653, hN3W0654]; exact hN3W0660
      have hN3W0662 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((2068477492865 : Int) * (274877906944) - (649057601297) * (549755813888)) * (549755813888) = (770362290271) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (2068477492865) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (649057601297) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (770362290271) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((2068477492881 : Int) * (1099511627776) - (2596230405179) * (549755813888)) * (1099511627776) = (1540724580583) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (2068477492881) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2596230405179) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1540724580583) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F03.g q11EdgeS005G011082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (770362290271) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1540724580583) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (770362290271)) * (274877906944000000000000) = (1717275123245116207619) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (770362290271) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1717275123245116207619) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1540724580583)) * (549755813888000000000000) = (3434550246581628737387) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1540724580583) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3434550246581628737387) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F03.g q11EdgeS005G011082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1717275123245116207619) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3434550246581628737387) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
      have hN3W0688 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 3 0 = (0 : Nat) := by decide +kernel
      have hN3W0689 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0690 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0691 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0692 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0693 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0694 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0695 : ((0 : Int) * (1)) * (1) = (0) * (1) * (3000000000000) := by decide +kernel
      have hN3W0696 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0691 hN3W0694 hN3W0692 hN3W0693 hN3W0695
      have hN3W0697 : ((0 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [hN3W0689, hN3W0690]; exact hN3W0696
      have hN3W0698 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0699 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0700 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0701 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0702 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0703 : ((0 : Int) * (1)) * (1) = (0) * (1) * (1) := by decide +kernel
      have hN3W0704 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0699 hN3W0702 hN3W0700 hN3W0701 hN3W0703
      have hN3W0705 : (Li2Lean.P0.Q11Data.q11RhoFQ 3) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0688]; change ((0 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0697, hN3W0698]; exact hN3W0704
      have hN3W0706 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((2956570148471 : Int) * (549755813888) - (2068477492881) * (549755813888)) * (274877906944) = (444046327795) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (2956570148471) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2068477492881) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (444046327795) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((2956570148475 : Int) * (549755813888) - (2068477492865) * (549755813888)) * (274877906944) = (444046327805) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (2956570148475) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2068477492865) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (444046327805) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F04.g q11EdgeS005G011082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (444046327795) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (444046327805) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (444046327795)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (444046327795) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (444046327805)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (444046327805) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F04.g q11EdgeS005G011082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (49406655053928661319680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (49406655053928661319680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((170645673427 : Int) * (49406655053928661319680000000000000000000000000) - (161465679254135815076324609061739483417476369127) * (274877906944)) * (49406655053928661319680000000000000000000000000) = (-130793763794699576431500274408123531879390431627) * (274877906944) * (49406655053928661319680000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (170645673427) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (161465679254135815076324609061739483417476369127) (49406655053928661319680000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-130793763794699576431500274408123531879390431627) (49406655053928661319680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (395253240431429290557440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (395253240431429290557440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((682582693891 : Int) * (395253240431429290557440000000000000000000000000) - (1291725433580922644840194548885109452244823569879) * (1099511627776)) * (395253240431429290557440000000000000000000000000) = (-1046350109839647762451933041633846787449901694879) * (1099511627776) * (395253240431429290557440000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (682582693891) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1291725433580922644840194548885109452244823569879) (395253240431429290557440000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1046350109839647762451933041633846787449901694879) (395253240431429290557440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082E0.g q11EdgeS005G011082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G011082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F00.g q11EdgeS005G011082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-130793763794699576431500274408123531879390431627) (49406655053928661319680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1046350109839647762451933041633846787449901694879) (395253240431429290557440000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (25769803776000000000000) + (58750218541) * (1)) * (25769803776000000000000) = (58750218541) * (1) * (25769803776000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (58750218541) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (58750218541) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (103079215104000000000000) + (235000874227) * (1)) * (103079215104000000000000) = (235000874227) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (235000874227) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (235000874227) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (58750218541) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (235000874227) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((58750218541 : Int) * (1) + (0) * (25769803776000000000000)) * (25769803776000000000000) = (58750218541) * (25769803776000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (58750218541) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (58750218541) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((235000874227 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (235000874227) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (235000874227) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (235000874227) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (58750218541) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (235000874227) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (343597383680000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (1610612736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((58750218541 : Int) * (343597383680000000000) + (2049811762138591561) * (25769803776000000000000)) * (1610612736000000000000) = (9608492638696536601) * (25769803776000000000000) * (343597383680000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (58750218541) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2049811762138591561) (343597383680000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9608492638696536601) (1610612736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((235000874227 : Int) * (5497558138880000000000) + (32796988749963171613) * (103079215104000000000000)) * (412316860416000000000000) = (2459774157187241367883) * (103079215104000000000000) * (5497558138880000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (235000874227) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (32796988749963171613) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2459774157187241367883) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9608492638696536601) (1610612736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2459774157187241367883) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (1610612736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((9608492638696536601 : Int) * (412316860416000000000000) + (3982794733816424896679) * (1610612736000000000000)) * (27487790694400000000000) = (429504589954849217769) * (1610612736000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (9608492638696536601) (1610612736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3982794733816424896679) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (429504589954849217769) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((2459774157187241367883 : Int) * (51539607552000000000000) + (497849350444364154119) * (412316860416000000000000)) * (82463372083200000000000) = (1288513792148430920167) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (2459774157187241367883) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (497849350444364154119) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1288513792148430920167) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (429504589954849217769) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (1288513792148430920167) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((429504589954849217769 : Int) * (8246337208320000000000) + (89456778862428076211) * (27487790694400000000000)) * (82463372083200000000000) = (2183081558488828415417) * (27487790694400000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (429504589954849217769) (27487790694400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (89456778862428076211) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2183081558488828415417) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((1288513792148430920167 : Int) * (1030792151040000000000) + (11182097363672728843) * (82463372083200000000000)) * (27487790694400000000000) = (727693860414083075869) * (82463372083200000000000) * (1030792151040000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (1288513792148430920167) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (11182097363672728843) (1030792151040000000000)) = (Li2Lean.P0.Q11Data.N3.frac (727693860414083075869) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P04.g q11EdgeS005G011082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2183081558488828415417) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (727693860414083075869) (27487790694400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (2147483648000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((2183081558488828415417 : Int) * (2147483648000000000000) + (27950232441958787181) * (82463372083200000000000)) * (412316860416000000000000) = (16281852421300229215837) * (82463372083200000000000) * (2147483648000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (2183081558488828415417) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (27950232441958787181) (2147483648000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16281852421300229215837) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((727693860414083075869 : Int) * (12884901888000000000000) + (167701394732167424617) * (27487790694400000000000)) * (412316860416000000000000) = (16281852537640603725779) * (27487790694400000000000) * (12884901888000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (727693860414083075869) (27487790694400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (167701394732167424617) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16281852537640603725779) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P04.g q11EdgeS005G011082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P05.g q11EdgeS005G011082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16281852421300229215837) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (16281852537640603725779) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((16281852421300229215837 : Int) * (51539607552000000000000) + (838566145584805294447) * (412316860416000000000000)) * (137438953472000000000000) = (7663460528659557190471) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (16281852421300229215837) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (838566145584805294447) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7663460528659557190471) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((16281852537640603725779 : Int) * (34359738368000000000000) + (559044097400286862961) * (412316860416000000000000)) * (412316860416000000000000) = (22990381706444046081311) * (412316860416000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (16281852537640603725779) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (559044097400286862961) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (22990381706444046081311) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P04.g q11EdgeS005G011082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P05.g q11EdgeS005G011082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P06.g q11EdgeS005G011082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7663460528659557190471) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (22990381706444046081311) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((7663460528659557190471 : Int) * (12884901888000000000000) + (242338174966165059467) * (137438953472000000000000)) * (412316860416000000000000) = (30745203184895953474357) * (137438953472000000000000) * (12884901888000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (7663460528659557190471) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (242338174966165059467) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (30745203184895953474357) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((22990381706444046081311 : Int) * (103079215104000000000000) + (1938705416323070475559) * (412316860416000000000000)) * (137438953472000000000000) = (10248401123912109327849) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (22990381706444046081311) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1938705416323070475559) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (10248401123912109327849) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P04.g q11EdgeS005G011082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P05.g q11EdgeS005G011082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P06.g q11EdgeS005G011082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P07.g q11EdgeS005G011082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (30745203184895953474357) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (10248401123912109327849) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (30745203184895953474357)) * (206158430208000000000000) = (30745203184895953474357) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (30745203184895953474357) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (30745203184895953474357) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (10248401123912109327849)) * (68719476736000000000000) = (10248401123912109327849) * (1) * (137438953472000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (10248401123912109327849) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (10248401123912109327849) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P04.g q11EdgeS005G011082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P05.g q11EdgeS005G011082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P06.g q11EdgeS005G011082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P07.g q11EdgeS005G011082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (30745203184895953474357) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (10248401123912109327849) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (49406655053928661319680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (12648103693805737297838080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-130793763794699576431500274408123531879390431627 : Int) * (68719476736000000000000) - (10248401123912109327849) * (49406655053928661319680000000000000000000000000)) * (12648103693805737297838080000000000000000000000000) = (-35369464112397868230404475513437356459035327449637) * (49406655053928661319680000000000000000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-130793763794699576431500274408123531879390431627) (49406655053928661319680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (10248401123912109327849) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-35369464112397868230404475513437356459035327449637) (12648103693805737297838080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (395253240431429290557440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (37944311081417211893514240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-1046350109839647762451933041633846787449901694879 : Int) * (206158430208000000000000) - (30745203184895953474357) * (395253240431429290557440000000000000000000000000)) * (37944311081417211893514240000000000000000000000000) = (-106108392253081772093886075578510684539718150599009) * (395253240431429290557440000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-1046350109839647762451933041633846787449901694879) (395253240431429290557440000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (30745203184895953474357) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-106108392253081772093886075578510684539718150599009) (37944311081417211893514240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082E0.g q11EdgeS005G011082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G011082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F00.g q11EdgeS005G011082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P04.g q11EdgeS005G011082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P05.g q11EdgeS005G011082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P06.g q11EdgeS005G011082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P07.g q11EdgeS005G011082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-35369464112397868230404475513437356459035327449637) (12648103693805737297838080000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-106108392253081772093886075578510684539718150599009) (37944311081417211893514240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (25769803776000000000000) + (15893480480532030280583) * (1)) * (25769803776000000000000) = (15893480480532030280583) * (1) * (25769803776000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (15893480480532030280583) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (15893480480532030280583) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (41231686041600000000000) + (25429568769172248558673) * (1)) * (41231686041600000000000) = (25429568769172248558673) * (1) * (41231686041600000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (25429568769172248558673) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (25429568769172248558673) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F01.g q11EdgeS005G011082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15893480480532030280583) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (25429568769172248558673) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((15893480480532030280583 : Int) * (109951162777600000000000) + (27122120712842562599567) * (25769803776000000000000)) * (1649267441664000000000000) = (1424014561446688376950817) * (25769803776000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (15893480480532030280583) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (27122120712842562599567) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1424014561446688376950817) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (1717986918400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((25429568769172248558673 : Int) * (1717986918400000000000) + (423783136143259405273) * (41231686041600000000000)) * (1649267441664000000000) = (1424014561464418971409) * (41231686041600000000000) * (1717986918400000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (25429568769172248558673) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (423783136143259405273) (1717986918400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1424014561464418971409) (1649267441664000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F01.g q11EdgeS005G011082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F02.g q11EdgeS005G011082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1424014561446688376950817) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1424014561464418971409) (1649267441664000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((1424014561446688376950817 : Int) * (274877906944000000000000) + (1717275123245116207619) * (1649267441664000000000000)) * (1649267441664000000000000) = (1434318212186159074196531) * (1649267441664000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (1424014561446688376950817) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1717275123245116207619) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1434318212186159074196531) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((1424014561464418971409 : Int) * (549755813888000000000000) + (3434550246581628737387) * (1649267441664000000000)) * (1649267441664000000000000) = (1434318212204163857621161) * (1649267441664000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (1424014561464418971409) (1649267441664000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3434550246581628737387) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1434318212204163857621161) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F01.g q11EdgeS005G011082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F02.g q11EdgeS005G011082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F03.g q11EdgeS005G011082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1434318212186159074196531) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1434318212204163857621161) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((1434318212186159074196531 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (1434318212186159074196531) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (1434318212186159074196531) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1434318212186159074196531) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((1434318212204163857621161 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (1434318212204163857621161) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (1434318212204163857621161) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1434318212204163857621161) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F01.g q11EdgeS005G011082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F02.g q11EdgeS005G011082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F03.g q11EdgeS005G011082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F04.g q11EdgeS005G011082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1434318212186159074196531) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1434318212204163857621161) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (12648103693805737297838080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (303554488651337695148113920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-35369464112397868230404475513437356459035327449637 : Int) * (1649267441664000000000000) - (1434318212204163857621161) * (12648103693805737297838080000000000000000000000000)) * (303554488651337695148113920000000000000000000000000) = (-1112859333334976966128207767543775371477493610744413) * (12648103693805737297838080000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-35369464112397868230404475513437356459035327449637) (12648103693805737297838080000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1434318212204163857621161) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1112859333334976966128207767543775371477493610744413) (303554488651337695148113920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (37944311081417211893514240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (303554488651337695148113920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-106108392253081772093886075578510684539718150599009 : Int) * (1649267441664000000000000) - (1434318212186159074196531) * (37944311081417211893514240000000000000000000000000)) * (303554488651337695148113920000000000000000000000000) = (-1112859332658768450550983716061855613278110195026447) * (37944311081417211893514240000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-106108392253081772093886075578510684539718150599009) (37944311081417211893514240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1434318212186159074196531) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1112859332658768450550983716061855613278110195026447) (303554488651337695148113920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082E0.g q11EdgeS005G011082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G011082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F00.g q11EdgeS005G011082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P04.g q11EdgeS005G011082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P05.g q11EdgeS005G011082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P06.g q11EdgeS005G011082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P07.g q11EdgeS005G011082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F01.g q11EdgeS005G011082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F02.g q11EdgeS005G011082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F03.g q11EdgeS005G011082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F04.g q11EdgeS005G011082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1112859333334976966128207767543775371477493610744413) (303554488651337695148113920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1112859332658768450550983716061855613278110195026447) (303554488651337695148113920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-192058141251) * (51539607552000000000000)) * (51539607552000000000000) = (13464738941566083314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-192058141251) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (13464738941566083314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-192058141329) * (103079215104000000000000)) * (103079215104000000000000) = (26929477890529219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-192058141329) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (26929477890529219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G011082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13464738941566083314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (26929477890529219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (13464738941566083314171)) * (25769803776000000000000) = (13464738941566083314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (13464738941566083314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (13464738941566083314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (26929477890529219454039)) * (51539607552000000000000) = (26929477890529219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (26929477890529219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (26929477890529219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G011082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13464738941566083314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (26929477890529219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (303554488651337695148113920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (303554488651337695148113920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-1112859333334976966128207767543775371477493610744413 : Int) * (51539607552000000000000) - (26929477890529219454039) * (303554488651337695148113920000000000000000000000000)) * (303554488651337695148113920000000000000000000000000) = (-1271466747690228231374975062918747617986829548244413) * (303554488651337695148113920000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-1112859333334976966128207767543775371477493610744413) (303554488651337695148113920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (26929477890529219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1271466747690228231374975062918747617986829548244413) (303554488651337695148113920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (303554488651337695148113920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (101184829550445898382704640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-1112859332658768450550983716061855613278110195026447 : Int) * (25769803776000000000000) - (13464738941566083314171) * (303554488651337695148113920000000000000000000000000)) * (101184829550445898382704640000000000000000000000000) = (-423822248990151018409881613509308108894031523342149) * (303554488651337695148113920000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-1112859332658768450550983716061855613278110195026447) (303554488651337695148113920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (13464738941566083314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-423822248990151018409881613509308108894031523342149) (101184829550445898382704640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082E0.g q11EdgeS005G011082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G011082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F00.g q11EdgeS005G011082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P04.g q11EdgeS005G011082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P05.g q11EdgeS005G011082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P06.g q11EdgeS005G011082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P07.g q11EdgeS005G011082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F01.g q11EdgeS005G011082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F02.g q11EdgeS005G011082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F03.g q11EdgeS005G011082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F04.g q11EdgeS005G011082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G011082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1271466747690228231374975062918747617986829548244413) (303554488651337695148113920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-423822248990151018409881613509308108894031523342149) (101184829550445898382704640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G011082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1271466747690228231374975062918747617986829548244413) (303554488651337695148113920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-423822248990151018409881613509308108894031523342149) (101184829550445898382704640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G011082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082E0.g q11EdgeS005G011082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G011082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F00.g q11EdgeS005G011082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P04.g q11EdgeS005G011082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P05.g q11EdgeS005G011082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P06.g q11EdgeS005G011082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P07.g q11EdgeS005G011082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F01.g q11EdgeS005G011082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F02.g q11EdgeS005G011082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F03.g q11EdgeS005G011082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F04.g q11EdgeS005G011082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G011082FS48.v))) q11EdgeS005G011082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082E0.g q11EdgeS005G011082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G011082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F00.g q11EdgeS005G011082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P00.g q11EdgeS005G011082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P01.g q11EdgeS005G011082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P02.g q11EdgeS005G011082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P03.g q11EdgeS005G011082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P04.g q11EdgeS005G011082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P05.g q11EdgeS005G011082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P06.g q11EdgeS005G011082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082P07.g q11EdgeS005G011082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F01.g q11EdgeS005G011082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F02.g q11EdgeS005G011082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F03.g q11EdgeS005G011082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G011082F04.g q11EdgeS005G011082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G011082FS48.v))) = q11EdgeS005G011082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G011082DCore_exact : q11DIcore q11EdgeS005G011082Xp q11EdgeS005G011082Yp q11EdgeS005G011082PE q11EdgeS005G011082FE q11EdgeS005G011082E0 q11EdgeS005G011082E2 q11LiteralS005G011082FS48 = q11EdgeS005G011082D := by
  refine q11DICore082_exact q11EdgeS005G011082Xp q11EdgeS005G011082Yp q11EdgeS005G011082PE q11EdgeS005G011082FE q11EdgeS005G011082E0 q11EdgeS005G011082E2 q11LiteralS005G011082FS48 q11EdgeGlobals082L11 q11EdgeS005G011082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G011082Xp = N3.frac (-189900861144150000) (150777145550319401) := by simp only [q11EdgeS005G011082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G011082Yp = N3.frac (-5902966331023142829) (30155429110063880200) := by simp only [q11EdgeS005G011082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G011082FS48.c0 = N3.frac (-138977492955592328200075354459048239640755776996053400081368955972461850698235991055488863474840841854082552040323373155392929510233330509411755169766658719660519137754841189845437114083681099015881514551473707990995016695085023801822684195374626796365544653542301992601384846065800837664197327435597753013919484611255631900565730757460022397211366064403199542814220038858675260968688049593890982645626589976689144681094091783142061093455781673180256121102224822168917746092267899276508296582752363737365848487823024976958993128631071907285631688404991662477486973800202846492009257135426871094934316768817616202673845531065314454656599303862525740275714048937898676422327841127823174861547516769308394265196741997040225235737784462300881170222543530452502759345520439391909851274392754249509803902467727562970803249466588799) (363165700366877188588581533675720545619051084208690420846125755899468969227555423152013913294571309154683903367832513399655848653009338002325699908531307413392011601736210961346332450221747124492150064864345498827614121542643401485186467476582848148488882870646318758546403821741963474500270386835026097146193821641582436027132117072082026395026318756302718757313844027955472212168629461137762281049487138214731037855937382844643827285422908332696015839998915950728127015953814902608722224655146160971379156282766578990866717109132159299498455072001985882301701232262624987504951216167692832607780405398112752005073161087908487450326081349854282164302460193429072194932942629617035347445782369847688726893535027069151440522190740355001911861382112779072952236681013056722855239762304824396364459617261751125029196750533411201) := by simp only [q11LiteralS005G011082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G011082FS48.c1 = N3.frac (-46261721071603262192121809259172784319693137059048825247902188332829899124507750723042579449067711347232294825319869790640120942924748840204544706259907638679476095246654455332741586714854025922939440258007078212911051182487707303258510327459635699246913816491072590600820419289742452971631178927524365176582560485351022695529304850834807942025091403369475321306150211242219601541787040473583966603305488542820557772415055336849334927717867607396323812724491357803862468126884977194283001871202800535393634056239985730769283144172296045933863549824187153752339187743921110440895558201195876707734538360697117756428285985536854615042971374645712761897688549876702353336338986031624417053051254624318277114506860008361543685766885735117578260381445956690307610157711196788419011492753316903120569751858527903454941713185811931137494427621010601) (54757087663100325750658237911978724738366638994610292694154397179966677353491641395523292010150834701190021733049133254301824284875923879201428129181527455477286160601414134722027539323037475895780156415803279505086265579741573455513888020684843354816744343425817323706813740317662761264579186505898394549285599644618206342012606036506453560626765130512347807169306432706845301749502931186025324469615391401784956090340154013075159640541233326062006366556993502300462929316934036145417050000056899756582442770043312911077355054310556637197638523203798261313301282002269209241386875549399804353190269505577009773644532958853346730102803021448241173887025862385296742025103702443701256150169859819158424840632451757487158643787435302622610179912010208307234821661999834592300502748551518597913154941775995546592616467025848631262494427621010601) := by simp only [q11LiteralS005G011082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G011082FS48.s0 = N3.frac (335521359044014822227366193753239726604263535929640402097103463124990098471668080000546868147341364231399914948723931844341008088052359767182339457178084123453188431836227359033578316536002376750325939926221493310910812662666770775174365168439228849254722829779081065894800031433542704187036361516851089760486618089400720596398429170939200902306965882106378690021819311665636728750036815294036714699772917647369059267314884991091255406177271595391199954569849981667986864536257901695318081129185134878230634532216739000164785978941747066933313920930178471575972848329608218553703583476978781161475147537659728701198969729889551989779470405077919975219604651136560178303492951951519619494725263777478035357942491015560656121582340093076420653413377555576712320090195467836927690733111232457544787077395030694894083976000000000) (363165700366877188588581533675720545619051084208690420846125755899468969227555423152013913294571309154683903367832513399655848653009338002325699908531307413392011601736210961346332450221747124492150064864345498827614121542643401485186467476582848148488882870646318758546403821741963474500270386835026097146193821641582436027132117072082026395026318756302718757313844027955472212168629461137762281049487138214731037855937382844643827285422908332696015839998915950728127015953814902608722224655146160971379156282766578990866717109132159299498455072001985882301701232262624987504951216167692832607780405398112752005073161087908487450326081349854282164302460193429072194932942629617035347445782369847688726893535027069151440522190740355001911861382112779072952236681013056722855239762304824396364459617261751125029196750533411201) := by simp only [q11LiteralS005G011082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G011082FS48.s1 = N3.frac (-29294911039933755222041839506545571439091036986235665654261680788672228055895119466850213996329510736593500006356560421342393876347993473332980950914397795755848126625537483946723220640013088385246518682249328479704972031184440134123639401691148647580531000761488878399106005032320591566883499360235694490838290202411993626743942206514494903535464273042689699089113271229429430709785244701173386318377368290143014080904145189503314546671219251358383855405293614512558177648533037509576490672474995019518623754606468891726185287154310016443420688386871101601195140654261273965275467618969164250895549501171001337498091864985627377028670753750659795132751653629650767994398601473698134417672121320743203642772542553721411240216830738474207003927732001655264889892381545713789915911648213052450655024421109102117073934279801542368435425500000000) (54757087663100325750658237911978724738366638994610292694154397179966677353491641395523292010150834701190021733049133254301824284875923879201428129181527455477286160601414134722027539323037475895780156415803279505086265579741573455513888020684843354816744343425817323706813740317662761264579186505898394549285599644618206342012606036506453560626765130512347807169306432706845301749502931186025324469615391401784956090340154013075159640541233326062006366556993502300462929316934036145417050000056899756582442770043312911077355054310556637197638523203798261313301282002269209241386875549399804353190269505577009773644532958853346730102803021448241173887025862385296742025103702443701256150169859819158424840632451757487158643787435302622610179912010208307234821661999834592300502748551518597913154941775995546592616467025848631262494427621010601) := by simp only [q11LiteralS005G011082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G011082FS48.v.lo = N3.frac (-192058141329) (1099511627776) := by simp only [q11LiteralS005G011082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G011082FS48.v.hi = N3.frac (-192058141251) (1099511627776) := by simp only [q11LiteralS005G011082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G011082FS48.d.lo = N3.frac (249564211977) (1099511627776) := by simp only [q11LiteralS005G011082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G011082FS48.d.hi = N3.frac (7798881651) (34359738368) := by simp only [q11LiteralS005G011082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G011082P00.g.lo = N3.frac (125091770597) (1099511627776) := by simp only [q11EdgeS005G011082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G011082P00.g.hi = N3.frac (125091770601) (1099511627776) := by simp only [q11EdgeS005G011082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G011082P00.l.lo = N3.frac (588416943849) (2199023255552) := by simp only [q11EdgeS005G011082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G011082P00.l.hi = N3.frac (588416943851) (2199023255552) := by simp only [q11EdgeS005G011082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G011082P00.a.lo = N3.frac (581696743347) (1099511627776) := by simp only [q11EdgeS005G011082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G011082P00.a.hi = N3.frac (581696743349) (1099511627776) := by simp only [q11EdgeS005G011082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G011082PE.getD 0 dflt).g.lo = q11EdgeS005G011082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G011082PE.getD 0 dflt).g.lo = N3.frac (125091770597) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G011082PE.getD 0 dflt).g.hi = q11EdgeS005G011082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G011082PE.getD 0 dflt).g.hi = N3.frac (125091770601) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G011082PE.getD 0 dflt).l.lo = q11EdgeS005G011082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G011082PE.getD 0 dflt).l.lo = N3.frac (588416943849) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G011082PE.getD 0 dflt).l.hi = q11EdgeS005G011082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G011082PE.getD 0 dflt).l.hi = N3.frac (588416943851) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G011082PE.getD 0 dflt).a.lo = q11EdgeS005G011082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G011082PE.getD 0 dflt).a.lo = N3.frac (581696743347) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G011082PE.getD 0 dflt).a.hi = q11EdgeS005G011082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G011082PE.getD 0 dflt).a.hi = N3.frac (581696743349) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-189900861144150000 : Int) * 1 < (0 : Int) * 150777145550319401 := by decide +kernel
  have hBridge38 : q11EdgeS005G011082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-189900861144150000 : Int) * (588416943851 : Int) * (20722653091931319988777910272 : Int) = (-6983805271819616135445103125 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) = N3.frac (-6983805271819616135445103125) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-189900861144150000 : Int) * (588416943849 : Int) * (20722653091931319988777910272 : Int) = (-6983805271795878527802084375 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) = N3.frac (-6983805271795878527802084375) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (30155429110063880200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-5902966331023142829 : Int) * 1 < (0 : Int) * 30155429110063880200 := by decide +kernel
  have hBridge52 : q11EdgeS005G011082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-5902966331023142829 : Int) * (581696743349 : Int) * (33156244947090111982044656435200 : Int) = (-3433736290854957290780182794321 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi) = N3.frac (-3433736290854957290780182794321) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-5902966331023142829 : Int) * (581696743347 : Int) * (33156244947090111982044656435200 : Int) = (-3433736290843151358118136508663 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo) = N3.frac (-3433736290843151358118136508663) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-6983805271819616135445103125 : Int) * 33156244947090111982044656435200 + (-3433736290854957290780182794321 : Int) * 20722653091931319988777910272) * (33156244947090111982044656435200 : Int) = (-14607824725766343107492347794321 : Int) * 20722653091931319988777910272 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) = N3.frac (-14607824725766343107492347794321) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-6983805271795878527802084375 : Int) * 33156244947090111982044656435200 + (-3433736290843151358118136508663 : Int) * 20722653091931319988777910272) * (33156244947090111982044656435200 : Int) = (-14607824725716557002601471508663 : Int) * 20722653091931319988777910272 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) = N3.frac (-14607824725716557002601471508663) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G011082P01.g.lo = N3.frac (22880054285) (274877906944) := by simp only [q11EdgeS005G011082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G011082P01.g.hi = N3.frac (91520217145) (1099511627776) := by simp only [q11EdgeS005G011082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G011082P01.l.lo = N3.frac (121962850873) (549755813888) := by simp only [q11EdgeS005G011082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G011082P01.l.hi = N3.frac (487851403501) (2199023255552) := by simp only [q11EdgeS005G011082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G011082P01.a.lo = N3.frac (486535643165) (1099511627776) := by simp only [q11EdgeS005G011082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G011082P01.a.hi = N3.frac (486535643167) (1099511627776) := by simp only [q11EdgeS005G011082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G011082PE.getD 1 dflt).g.lo = q11EdgeS005G011082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G011082PE.getD 1 dflt).g.lo = N3.frac (22880054285) (274877906944) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G011082PE.getD 1 dflt).g.hi = q11EdgeS005G011082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G011082PE.getD 1 dflt).g.hi = N3.frac (91520217145) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G011082PE.getD 1 dflt).l.lo = q11EdgeS005G011082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G011082PE.getD 1 dflt).l.lo = N3.frac (121962850873) (549755813888) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G011082PE.getD 1 dflt).l.hi = q11EdgeS005G011082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G011082PE.getD 1 dflt).l.hi = N3.frac (487851403501) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G011082PE.getD 1 dflt).a.lo = q11EdgeS005G011082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G011082PE.getD 1 dflt).a.lo = N3.frac (486535643165) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G011082PE.getD 1 dflt).a.hi = q11EdgeS005G011082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G011082PE.getD 1 dflt).a.hi = N3.frac (486535643167) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-189900861144150000 : Int) * (487851403501 : Int) * (20722653091931319988777910272 : Int) = (-5790212602201380885979321875 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) = N3.frac (-5790212602201380885979321875) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-189900861144150000 : Int) * (121962850873 : Int) * (5180663272982829997194477568 : Int) = (-1447553150523640412896434375 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge100 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) = N3.frac (-1447553150523640412896434375) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-5902966331023142829 : Int) * (486535643167 : Int) * (33156244947090111982044656435200 : Int) = (-2872003520457491021469218899443 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi) = N3.frac (-2872003520457491021469218899443) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-5902966331023142829 : Int) * (486535643165 : Int) * (6631248989418022396408931287040 : Int) = (-574400704089137017761434522757 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo) = N3.frac (-574400704089137017761434522757) (6631248989418022396408931287040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-5790212602201380885979321875 : Int) * 33156244947090111982044656435200 + (-2872003520457491021469218899443 : Int) * 20722653091931319988777910272) * (33156244947090111982044656435200 : Int) = (-12136343683979700439036133899443 : Int) * 20722653091931319988777910272 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) = N3.frac (-12136343683979700439036133899443) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-1447553150523640412896434375 : Int) * 6631248989418022396408931287040 + (-574400704089137017761434522757 : Int) * 5180663272982829997194477568) * (6631248989418022396408931287040 : Int) = (-2427268736759396746268870522757 : Int) * 5180663272982829997194477568 * 6631248989418022396408931287040 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) = N3.frac (-2427268736759396746268870522757) (6631248989418022396408931287040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G011082P02.g.lo = N3.frac (31909598887) (549755813888) := by simp only [q11EdgeS005G011082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G011082P02.g.hi = N3.frac (63819197829) (1099511627776) := by simp only [q11EdgeS005G011082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G011082P02.l.lo = N3.frac (200634657683) (1099511627776) := by simp only [q11EdgeS005G011082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G011082P02.l.hi = N3.frac (100317328905) (549755813888) := by simp only [q11EdgeS005G011082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G011082P02.a.lo = N3.frac (382897172141) (1099511627776) := by simp only [q11EdgeS005G011082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G011082P02.a.hi = N3.frac (382897172143) (1099511627776) := by simp only [q11EdgeS005G011082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G011082PE.getD 2 dflt).g.lo = q11EdgeS005G011082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G011082PE.getD 2 dflt).g.lo = N3.frac (31909598887) (549755813888) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G011082PE.getD 2 dflt).g.hi = q11EdgeS005G011082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G011082PE.getD 2 dflt).g.hi = N3.frac (63819197829) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G011082PE.getD 2 dflt).l.lo = q11EdgeS005G011082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G011082PE.getD 2 dflt).l.lo = N3.frac (200634657683) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G011082PE.getD 2 dflt).l.hi = q11EdgeS005G011082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G011082PE.getD 2 dflt).l.hi = N3.frac (100317328905) (549755813888) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G011082PE.getD 2 dflt).a.lo = q11EdgeS005G011082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G011082PE.getD 2 dflt).a.lo = N3.frac (382897172141) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G011082PE.getD 2 dflt).a.hi = q11EdgeS005G011082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G011082PE.getD 2 dflt).a.hi = N3.frac (382897172143) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-189900861144150000 : Int) * (100317328905 : Int) * (5180663272982829997194477568 : Int) = (-1190646696671276885415984375 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge143 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) = N3.frac (-1190646696671276885415984375) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (10361326545965659994388955136 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-189900861144150000 : Int) * (200634657683 : Int) * (10361326545965659994388955136 : Int) = (-2381293391835215685500278125 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) = N3.frac (-2381293391835215685500278125) (10361326545965659994388955136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-5902966331023142829 : Int) * (382897172143 : Int) * (33156244947090111982044656435200 : Int) = (-2260229115404101441112489012547 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi) = N3.frac (-2260229115404101441112489012547) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-5902966331023142829 : Int) * (382897172141 : Int) * (33156244947090111982044656435200 : Int) = (-2260229115392295508450442726889 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo) = N3.frac (-2260229115392295508450442726889) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-1190646696671276885415984375 : Int) * 33156244947090111982044656435200 + (-2260229115404101441112489012547 : Int) * 5180663272982829997194477568) * (33156244947090111982044656435200 : Int) = (-9880367974100273507774789012547 : Int) * 5180663272982829997194477568 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) = N3.frac (-9880367974100273507774789012547) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (10361326545965659994388955136 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-2381293391835215685500278125 : Int) * 33156244947090111982044656435200 + (-2260229115392295508450442726889 : Int) * 10361326545965659994388955136) * (33156244947090111982044656435200 : Int) = (-9880367969264985702051332726889 : Int) * 10361326545965659994388955136 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) = N3.frac (-9880367969264985702051332726889) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G011082P03.g.lo = N3.frac (20490316233) (549755813888) := by simp only [q11EdgeS005G011082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G011082P03.g.hi = N3.frac (20490316399) (549755813888) := by simp only [q11EdgeS005G011082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G011082P03.l.lo = N3.frac (83240494087) (549755813888) := by simp only [q11EdgeS005G011082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G011082P03.l.hi = N3.frac (332961978661) (2199023255552) := by simp only [q11EdgeS005G011082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G011082P03.a.lo = N3.frac (271670626115) (1099511627776) := by simp only [q11EdgeS005G011082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G011082P03.a.hi = N3.frac (271670626117) (1099511627776) := by simp only [q11EdgeS005G011082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G011082PE.getD 3 dflt).g.lo = q11EdgeS005G011082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G011082PE.getD 3 dflt).g.lo = N3.frac (20490316233) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G011082PE.getD 3 dflt).g.hi = q11EdgeS005G011082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G011082PE.getD 3 dflt).g.hi = N3.frac (20490316399) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G011082PE.getD 3 dflt).l.lo = q11EdgeS005G011082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G011082PE.getD 3 dflt).l.lo = N3.frac (83240494087) (549755813888) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G011082PE.getD 3 dflt).l.hi = q11EdgeS005G011082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G011082PE.getD 3 dflt).l.hi = N3.frac (332961978661) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G011082PE.getD 3 dflt).a.lo = q11EdgeS005G011082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G011082PE.getD 3 dflt).a.lo = N3.frac (271670626115) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G011082PE.getD 3 dflt).a.hi = q11EdgeS005G011082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G011082PE.getD 3 dflt).a.hi = N3.frac (271670626117) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-189900861144150000 : Int) * (332961978661 : Int) * (20722653091931319988777910272 : Int) = (-3951860404748999771561446875 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) = N3.frac (-3951860404748999771561446875) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-189900861144150000 : Int) * (83240494087 : Int) * (5180663272982829997194477568 : Int) = (-987965094324114133102565625 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge196 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) = N3.frac (-987965094324114133102565625) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-5902966331023142829 : Int) * (271670626117 : Int) * (33156244947090111982044656435200 : Int) = (-1603662559096627493571548664993 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi) = N3.frac (-1603662559096627493571548664993) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-5902966331023142829 : Int) * (271670626115 : Int) * (6631248989418022396408931287040 : Int) = (-320732511816964312181900475867 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo) = N3.frac (-320732511816964312181900475867) (6631248989418022396408931287040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-3951860404748999771561446875 : Int) * 33156244947090111982044656435200 + (-1603662559096627493571548664993 : Int) * 20722653091931319988777910272) * (33156244947090111982044656435200 : Int) = (-7926639206695027128069863664993 : Int) * 20722653091931319988777910272 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) = N3.frac (-7926639206695027128069863664993) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-987965094324114133102565625 : Int) * 6631248989418022396408931287040 + (-320732511816964312181900475867 : Int) * 5180663272982829997194477568) * (6631248989418022396408931287040 : Int) = (-1585327832551830402553184475867 : Int) * 5180663272982829997194477568 * 6631248989418022396408931287040 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) = N3.frac (-1585327832551830402553184475867) (6631248989418022396408931287040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G011082P04.g.lo = N3.frac (10867209555) (549755813888) := by simp only [q11EdgeS005G011082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G011082P04.g.hi = N3.frac (21734419115) (1099511627776) := by simp only [q11EdgeS005G011082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G011082P04.l.lo = N3.frac (143459989235) (1099511627776) := by simp only [q11EdgeS005G011082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G011082P04.l.hi = N3.frac (286919978485) (2199023255552) := by simp only [q11EdgeS005G011082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G011082P04.a.lo = N3.frac (77242635637) (549755813888) := by simp only [q11EdgeS005G011082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G011082P04.a.hi = N3.frac (38621317819) (274877906944) := by simp only [q11EdgeS005G011082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G011082PE.getD 4 dflt).g.lo = q11EdgeS005G011082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G011082PE.getD 4 dflt).g.lo = N3.frac (10867209555) (549755813888) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G011082PE.getD 4 dflt).g.hi = q11EdgeS005G011082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G011082PE.getD 4 dflt).g.hi = N3.frac (21734419115) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G011082PE.getD 4 dflt).l.lo = q11EdgeS005G011082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G011082PE.getD 4 dflt).l.lo = N3.frac (143459989235) (1099511627776) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G011082PE.getD 4 dflt).l.hi = q11EdgeS005G011082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G011082PE.getD 4 dflt).l.hi = N3.frac (286919978485) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G011082PE.getD 4 dflt).a.lo = q11EdgeS005G011082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G011082PE.getD 4 dflt).a.lo = N3.frac (77242635637) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G011082PE.getD 4 dflt).a.hi = q11EdgeS005G011082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G011082PE.getD 4 dflt).a.hi = N3.frac (38621317819) (274877906944) := hBridge233.trans hBridge222
  have hInt235 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-189900861144150000 : Int) * (286919978485 : Int) * (20722653091931319988777910272 : Int) = (-3405396937110155655225796875 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) = N3.frac (-3405396937110155655225796875) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (10361326545965659994388955136 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-189900861144150000 : Int) * (143459989235 : Int) * (10361326545965659994388955136 : Int) = (-1702698468466061798951578125 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge244 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) = N3.frac (-1702698468466061798951578125) (10361326545965659994388955136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-5902966331023142829 : Int) * (38621317819 : Int) * (8289061236772527995511164108800 : Int) = (-227980338745301158643039769951 : Int) * 30155429110063880200 * 274877906944 := by decide +kernel
  have hBridge249 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi) = N3.frac (-227980338745301158643039769951) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-5902966331023142829 : Int) * (77242635637 : Int) * (16578122473545055991022328217600 : Int) = (-455960677484699350955056397073 : Int) * 30155429110063880200 * 549755813888 := by decide +kernel
  have hBridge254 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo) = N3.frac (-455960677484699350955056397073) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-3405396937110155655225796875 : Int) * 8289061236772527995511164108800 + (-227980338745301158643039769951 : Int) * 20722653091931319988777910272) * (8289061236772527995511164108800 : Int) = (-1590139113589363420733358519951 : Int) * 20722653091931319988777910272 * 8289061236772527995511164108800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)) = N3.frac (-1590139113589363420733358519951) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (10361326545965659994388955136 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-1702698468466061798951578125 : Int) * 16578122473545055991022328217600 + (-455960677484699350955056397073 : Int) * 10361326545965659994388955136) * (16578122473545055991022328217600 : Int) = (-3180278227030398229277581397073 : Int) * 10361326545965659994388955136 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)) = N3.frac (-3180278227030398229277581397073) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G011082P05.g.lo = N3.frac (4587526003) (1099511627776) := by simp only [q11EdgeS005G011082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G011082P05.g.hi = N3.frac (4587526007) (1099511627776) := by simp only [q11EdgeS005G011082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G011082P05.l.lo = N3.frac (266173794401) (2199023255552) := by simp only [q11EdgeS005G011082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G011082P05.l.hi = N3.frac (33271724301) (274877906944) := by simp only [q11EdgeS005G011082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G011082P05.a.lo = N3.frac (33671800009) (1099511627776) := by simp only [q11EdgeS005G011082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G011082P05.a.hi = N3.frac (33671800011) (1099511627776) := by simp only [q11EdgeS005G011082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G011082PE.getD 5 dflt).g.lo = q11EdgeS005G011082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G011082PE.getD 5 dflt).g.lo = N3.frac (4587526003) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G011082PE.getD 5 dflt).g.hi = q11EdgeS005G011082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G011082PE.getD 5 dflt).g.hi = N3.frac (4587526007) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G011082PE.getD 5 dflt).l.lo = q11EdgeS005G011082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G011082PE.getD 5 dflt).l.lo = N3.frac (266173794401) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G011082PE.getD 5 dflt).l.hi = q11EdgeS005G011082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G011082PE.getD 5 dflt).l.hi = N3.frac (33271724301) (274877906944) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G011082PE.getD 5 dflt).a.lo = q11EdgeS005G011082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G011082PE.getD 5 dflt).a.lo = N3.frac (33671800009) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G011082PE.getD 5 dflt).a.hi = q11EdgeS005G011082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G011082PE.getD 5 dflt).a.hi = N3.frac (33671800011) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-189900861144150000 : Int) * (33271724301 : Int) * (2590331636491414998597238784 : Int) = (-394895568531915138686821875 : Int) * 150777145550319401 * 274877906944 := by decide +kernel
  have hBridge287 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) = N3.frac (-394895568531915138686821875) (2590331636491414998597238784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-189900861144150000 : Int) * (266173794401 : Int) * (20722653091931319988777910272 : Int) = (-3159164548172239482744009375 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) = N3.frac (-3159164548172239482744009375) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-5902966331023142829 : Int) * (33671800011 : Int) * (33156244947090111982044656435200 : Int) = (-198763501769877690350776771119 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi) = N3.frac (-198763501769877690350776771119) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-5902966331023142829 : Int) * (33671800009 : Int) * (33156244947090111982044656435200 : Int) = (-198763501758071757688730485461 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo) = N3.frac (-198763501758071757688730485461) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-394895568531915138686821875 : Int) * 33156244947090111982044656435200 + (-198763501769877690350776771119 : Int) * 2590331636491414998597238784) * (33156244947090111982044656435200 : Int) = (-5253426778978391465542096771119 : Int) * 2590331636491414998597238784 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi)) = N3.frac (-5253426778978391465542096771119) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-3159164548172239482744009375 : Int) * 33156244947090111982044656435200 + (-198763501758071757688730485461 : Int) * 20722653091931319988777910272) * (33156244947090111982044656435200 : Int) = (-5253426778833654930079145485461 : Int) * 20722653091931319988777910272 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo)) = N3.frac (-5253426778833654930079145485461) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G011082P06.g.lo = N3.frac (-12096129249) (1099511627776) := by simp only [q11EdgeS005G011082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G011082P06.g.hi = N3.frac (-12096129245) (1099511627776) := by simp only [q11EdgeS005G011082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G011082P06.l.lo = N3.frac (68046561949) (549755813888) := by simp only [q11EdgeS005G011082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G011082P06.l.hi = N3.frac (68046561951) (549755813888) := by simp only [q11EdgeS005G011082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G011082P06.a.lo = N3.frac (-43978586179) (549755813888) := by simp only [q11EdgeS005G011082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G011082P06.a.hi = N3.frac (-21989293089) (274877906944) := by simp only [q11EdgeS005G011082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G011082PE.getD 6 dflt).g.lo = q11EdgeS005G011082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G011082PE.getD 6 dflt).g.lo = N3.frac (-12096129249) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G011082PE.getD 6 dflt).g.hi = q11EdgeS005G011082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G011082PE.getD 6 dflt).g.hi = N3.frac (-12096129245) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G011082PE.getD 6 dflt).l.lo = q11EdgeS005G011082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G011082PE.getD 6 dflt).l.lo = N3.frac (68046561949) (549755813888) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G011082PE.getD 6 dflt).l.hi = q11EdgeS005G011082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G011082PE.getD 6 dflt).l.hi = N3.frac (68046561951) (549755813888) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G011082PE.getD 6 dflt).a.lo = q11EdgeS005G011082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G011082PE.getD 6 dflt).a.lo = N3.frac (-43978586179) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G011082PE.getD 6 dflt).a.hi = q11EdgeS005G011082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G011082PE.getD 6 dflt).a.hi = N3.frac (-21989293089) (274877906944) := hBridge329.trans hBridge318
  have hInt331 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-189900861144150000 : Int) * (68046561951 : Int) * (5180663272982829997194477568 : Int) = (-807631294524603232264790625 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge335 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) = N3.frac (-807631294524603232264790625) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-189900861144150000 : Int) * (68046561949 : Int) * (5180663272982829997194477568 : Int) = (-807631294500865624621771875 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge340 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) = N3.frac (-807631294500865624621771875) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-5902966331023142829 : Int) * (-21989293089 : Int) * (8289061236772527995511164108800 : Int) = (129802056747366880908789608781 : Int) * 30155429110063880200 * 274877906944 := by decide +kernel
  have hBridge345 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi) = N3.frac (129802056747366880908789608781) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-5902966331023142829 : Int) * (-43978586179 : Int) * (16578122473545055991022328217600 : Int) = (259604113500636728148602360391 : Int) * 30155429110063880200 * 549755813888 := by decide +kernel
  have hBridge350 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo) = N3.frac (259604113500636728148602360391) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-807631294524603232264790625 : Int) * 8289061236772527995511164108800 + (129802056747366880908789608781 : Int) * 5180663272982829997194477568) * (8289061236772527995511164108800 : Int) = (-1162408014491998290714875391219 : Int) * 5180663272982829997194477568 * 8289061236772527995511164108800 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi)) = N3.frac (-1162408014491998290714875391219) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-807631294500865624621771875 : Int) * 16578122473545055991022328217600 + (259604113500636728148602360391 : Int) * 5180663272982829997194477568) * (16578122473545055991022328217600 : Int) = (-2324816028902133270641067639609 : Int) * 5180663272982829997194477568 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo)) = N3.frac (-2324816028902133270641067639609) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G011082P07.g.lo = N3.frac (-14992770181) (549755813888) := by simp only [q11EdgeS005G011082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G011082P07.g.hi = N3.frac (-29985540355) (1099511627776) := by simp only [q11EdgeS005G011082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G011082P07.l.lo = N3.frac (304526944403) (2199023255552) := by simp only [q11EdgeS005G011082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G011082P07.l.hi = N3.frac (152263472217) (1099511627776) := by simp only [q11EdgeS005G011082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G011082P07.a.lo = N3.frac (-207474810393) (1099511627776) := by simp only [q11EdgeS005G011082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G011082P07.a.hi = N3.frac (-207474810391) (1099511627776) := by simp only [q11EdgeS005G011082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G011082PE.getD 7 dflt).g.lo = q11EdgeS005G011082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G011082PE.getD 7 dflt).g.lo = N3.frac (-14992770181) (549755813888) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G011082PE.getD 7 dflt).g.hi = q11EdgeS005G011082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G011082PE.getD 7 dflt).g.hi = N3.frac (-29985540355) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G011082PE.getD 7 dflt).l.lo = q11EdgeS005G011082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G011082PE.getD 7 dflt).l.lo = N3.frac (304526944403) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G011082PE.getD 7 dflt).l.hi = q11EdgeS005G011082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G011082PE.getD 7 dflt).l.hi = N3.frac (152263472217) (1099511627776) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G011082PE.getD 7 dflt).a.lo = q11EdgeS005G011082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G011082PE.getD 7 dflt).a.lo = N3.frac (-207474810393) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G011082PE.getD 7 dflt).a.hi = q11EdgeS005G011082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G011082PE.getD 7 dflt).a.hi = N3.frac (-207474810391) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (10361326545965659994388955136 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-189900861144150000 : Int) * (152263472217 : Int) * (10361326545965659994388955136 : Int) = (-1807185280925416147317534375 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge383 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) = N3.frac (-1807185280925416147317534375) (10361326545965659994388955136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-189900861144150000 : Int) * (304526944403 : Int) * (20722653091931319988777910272 : Int) = (-3614370561482899376168278125 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) = N3.frac (-3614370561482899376168278125) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-5902966331023142829 : Int) * (-207474810391 : Int) * (33156244947090111982044656435200 : Int) = (1224716820273483499479686336139 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi) = N3.frac (1224716820273483499479686336139) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-5902966331023142829 : Int) * (-207474810393 : Int) * (33156244947090111982044656435200 : Int) = (1224716820285289432141732621797 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo) = N3.frac (1224716820285289432141732621797) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (10361326545965659994388955136 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-1807185280925416147317534375 : Int) * 33156244947090111982044656435200 + (1224716820273483499479686336139 : Int) * 10361326545965659994388955136) * (33156244947090111982044656435200 : Int) = (-4558276078687848171936423663861 : Int) * 10361326545965659994388955136 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi)) = N3.frac (-4558276078687848171936423663861) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-3614370561482899376168278125 : Int) * 33156244947090111982044656435200 + (1224716820285289432141732621797 : Int) * 20722653091931319988777910272) * (33156244947090111982044656435200 : Int) = (-4558276078087349569727512378203 : Int) * 20722653091931319988777910272 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo)) = N3.frac (-4558276078087349569727512378203) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G011082P08.g.lo = N3.frac (-12666266199) (274877906944) := by simp only [q11EdgeS005G011082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G011082P08.g.hi = N3.frac (-25332532313) (549755813888) := by simp only [q11EdgeS005G011082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G011082P08.l.lo = N3.frac (360970223289) (2199023255552) := by simp only [q11EdgeS005G011082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G011082P08.l.hi = N3.frac (90242556067) (549755813888) := by simp only [q11EdgeS005G011082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G011082P08.a.lo = N3.frac (-322245512129) (1099511627776) := by simp only [q11EdgeS005G011082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G011082P08.a.hi = N3.frac (-322245512127) (1099511627776) := by simp only [q11EdgeS005G011082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G011082PE.getD 8 dflt).g.lo = q11EdgeS005G011082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G011082PE.getD 8 dflt).g.lo = N3.frac (-12666266199) (274877906944) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G011082PE.getD 8 dflt).g.hi = q11EdgeS005G011082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G011082PE.getD 8 dflt).g.hi = N3.frac (-25332532313) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G011082PE.getD 8 dflt).l.lo = q11EdgeS005G011082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G011082PE.getD 8 dflt).l.lo = N3.frac (360970223289) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G011082PE.getD 8 dflt).l.hi = q11EdgeS005G011082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G011082PE.getD 8 dflt).l.hi = N3.frac (90242556067) (549755813888) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G011082PE.getD 8 dflt).a.lo = q11EdgeS005G011082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G011082PE.getD 8 dflt).a.lo = N3.frac (-322245512129) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G011082PE.getD 8 dflt).a.hi = q11EdgeS005G011082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G011082PE.getD 8 dflt).a.hi = N3.frac (-322245512127) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-189900861144150000 : Int) * (90242556067 : Int) * (5180663272982829997194477568 : Int) = (-1071071194310783634003628125 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge431 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) = N3.frac (-1071071194310783634003628125) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-189900861144150000 : Int) * (360970223289 : Int) * (20722653091931319988777910272 : Int) = (-4284284765623575594756834375 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) = N3.frac (-4284284765623575594756834375) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-5902966331023142829 : Int) * (-322245512127 : Int) * (33156244947090111982044656435200 : Int) = (1902204408408990868820172587283 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi) = N3.frac (1902204408408990868820172587283) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-5902966331023142829 : Int) * (-322245512129 : Int) * (33156244947090111982044656435200 : Int) = (1902204408420796801482218872941 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo) = N3.frac (1902204408420796801482218872941) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-1071071194310783634003628125 : Int) * 33156244947090111982044656435200 + (1902204408408990868820172587283 : Int) * 5180663272982829997194477568) * (33156244947090111982044656435200 : Int) = (-4952651235180024388803047412717 : Int) * 5180663272982829997194477568 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi)) = N3.frac (-4952651235180024388803047412717) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-4284284765623575594756834375 : Int) * 33156244947090111982044656435200 + (1902204408420796801482218872941 : Int) * 20722653091931319988777910272) * (33156244947090111982044656435200 : Int) = (-4952651216576924150128716127059 : Int) * 20722653091931319988777910272 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo)) = N3.frac (-4952651216576924150128716127059) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G011082F00.g.lo = N3.frac (477012689143) (1099511627776) := by simp only [q11EdgeS005G011082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G011082F00.g.hi = N3.frac (119253172287) (274877906944) := by simp only [q11EdgeS005G011082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G011082F00.l.lo = N3.frac (1299175783953) (2199023255552) := by simp only [q11EdgeS005G011082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G011082F00.l.hi = N3.frac (324793945989) (549755813888) := by simp only [q11EdgeS005G011082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G011082F00.a.lo = N3.frac (984987741979) (1099511627776) := by simp only [q11EdgeS005G011082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G011082F00.a.hi = N3.frac (984987741981) (1099511627776) := by simp only [q11EdgeS005G011082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G011082FE.getD 0 dflt).g.lo = q11EdgeS005G011082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G011082FE.getD 0 dflt).g.lo = N3.frac (477012689143) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G011082FE.getD 0 dflt).g.hi = q11EdgeS005G011082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G011082FE.getD 0 dflt).g.hi = N3.frac (119253172287) (274877906944) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G011082FE.getD 0 dflt).l.lo = q11EdgeS005G011082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G011082FE.getD 0 dflt).l.lo = N3.frac (1299175783953) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G011082FE.getD 0 dflt).l.hi = q11EdgeS005G011082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G011082FE.getD 0 dflt).l.hi = N3.frac (324793945989) (549755813888) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G011082FE.getD 0 dflt).a.lo = q11EdgeS005G011082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G011082FE.getD 0 dflt).a.lo = N3.frac (984987741979) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G011082FE.getD 0 dflt).a.hi = q11EdgeS005G011082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G011082FE.getD 0 dflt).a.hi = N3.frac (984987741981) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-189900861144150000 : Int) * (324793945989 : Int) * (5180663272982829997194477568 : Int) = (-3854915627357352740207146875 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge479 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) = N3.frac (-3854915627357352740207146875) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-189900861144150000 : Int) * (1299175783953 : Int) * (20722653091931319988777910272 : Int) = (-15419662509393804549364059375 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) = N3.frac (-15419662509393804549364059375) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-5902966331023142829 : Int) * (984987741981 : Int) * (33156244947090111982044656435200 : Int) = (-5814349477384353644590762404249 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi) = N3.frac (-5814349477384353644590762404249) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-5902966331023142829 : Int) * (984987741979 : Int) * (33156244947090111982044656435200 : Int) = (-5814349477372547711928716118591 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo) = N3.frac (-5814349477372547711928716118591) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-3854915627357352740207146875 : Int) * 33156244947090111982044656435200 + (-5814349477384353644590762404249 : Int) * 5180663272982829997194477568) * (33156244947090111982044656435200 : Int) = (-30485809492471411181916502404249 : Int) * 5180663272982829997194477568 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi)) = N3.frac (-30485809492471411181916502404249) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-15419662509393804549364059375 : Int) * 33156244947090111982044656435200 + (-5814349477372547711928716118591 : Int) * 20722653091931319988777910272) * (33156244947090111982044656435200 : Int) = (-30485809492402634990911211118591 : Int) * 20722653091931319988777910272 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo)) = N3.frac (-30485809492402634990911211118591) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G011082F01.g.lo = N3.frac (337107658913) (274877906944) := by simp only [q11EdgeS005G011082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G011082F01.g.hi = N3.frac (674215317829) (549755813888) := by simp only [q11EdgeS005G011082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G011082F01.l.lo = N3.frac (2151840872273) (2199023255552) := by simp only [q11EdgeS005G011082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G011082F01.l.hi = N3.frac (2151840872275) (2199023255552) := by simp only [q11EdgeS005G011082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G011082F01.a.lo = N3.frac (622826688411) (549755813888) := by simp only [q11EdgeS005G011082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G011082F01.a.hi = N3.frac (155706672103) (137438953472) := by simp only [q11EdgeS005G011082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G011082FE.getD 1 dflt).g.lo = q11EdgeS005G011082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G011082FE.getD 1 dflt).g.lo = N3.frac (337107658913) (274877906944) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G011082FE.getD 1 dflt).g.hi = q11EdgeS005G011082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G011082FE.getD 1 dflt).g.hi = N3.frac (674215317829) (549755813888) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G011082FE.getD 1 dflt).l.lo = q11EdgeS005G011082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G011082FE.getD 1 dflt).l.lo = N3.frac (2151840872273) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G011082FE.getD 1 dflt).l.hi = q11EdgeS005G011082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G011082FE.getD 1 dflt).l.hi = N3.frac (2151840872275) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G011082FE.getD 1 dflt).a.lo = q11EdgeS005G011082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G011082FE.getD 1 dflt).a.lo = N3.frac (622826688411) (549755813888) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G011082FE.getD 1 dflt).a.hi = q11EdgeS005G011082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G011082FE.getD 1 dflt).a.hi = N3.frac (155706672103) (137438953472) := hBridge521.trans hBridge510
  have hInt523 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-189900861144150000 : Int) * (2151840872275 : Int) * (20722653091931319988777910272 : Int) = (-25539777168137586907090078125 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) = N3.frac (-25539777168137586907090078125) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-189900861144150000 : Int) * (2151840872273 : Int) * (20722653091931319988777910272 : Int) = (-25539777168113849299447059375 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) = N3.frac (-25539777168113849299447059375) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-5902966331023142829 : Int) * (155706672103 : Int) * (4144530618386263997755582054400 : Int) = (-919131242939669456979638799387 : Int) * 30155429110063880200 * 137438953472 := by decide +kernel
  have hBridge537 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi) = N3.frac (-919131242939669456979638799387) (4144530618386263997755582054400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-5902966331023142829 : Int) * (622826688411 : Int) * (16578122473545055991022328217600 : Int) = (-3676524971752774861587532054719 : Int) * 30155429110063880200 * 549755813888 := by decide +kernel
  have hBridge542 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo) = N3.frac (-3676524971752774861587532054719) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-25539777168137586907090078125 : Int) * 4144530618386263997755582054400 + (-919131242939669456979638799387 : Int) * 20722653091931319988777910272) * (4144530618386263997755582054400 : Int) = (-6027086676567186838397654424387 : Int) * 20722653091931319988777910272 * 4144530618386263997755582054400 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi)) = N3.frac (-6027086676567186838397654424387) (4144530618386263997755582054400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-25539777168113849299447059375 : Int) * 16578122473545055991022328217600 + (-3676524971752774861587532054719 : Int) * 20722653091931319988777910272) * (16578122473545055991022328217600 : Int) = (-24108346706243854301145179554719 : Int) * 20722653091931319988777910272 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo)) = N3.frac (-24108346706243854301145179554719) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G011082F02.g.lo = N3.frac (2596230405179) (1099511627776) := by simp only [q11EdgeS005G011082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G011082F02.g.hi = N3.frac (649057601297) (274877906944) := by simp only [q11EdgeS005G011082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G011082F02.l.lo = N3.frac (175719611873) (137438953472) := by simp only [q11EdgeS005G011082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G011082F02.l.hi = N3.frac (2811513789971) (2199023255552) := by simp only [q11EdgeS005G011082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G011082F02.a.lo = N3.frac (687886689437) (549755813888) := by simp only [q11EdgeS005G011082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G011082F02.a.hi = N3.frac (343943344719) (274877906944) := by simp only [q11EdgeS005G011082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G011082FE.getD 2 dflt).g.lo = q11EdgeS005G011082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G011082FE.getD 2 dflt).g.lo = N3.frac (2596230405179) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G011082FE.getD 2 dflt).g.hi = q11EdgeS005G011082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G011082FE.getD 2 dflt).g.hi = N3.frac (649057601297) (274877906944) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G011082FE.getD 2 dflt).l.lo = q11EdgeS005G011082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G011082FE.getD 2 dflt).l.lo = N3.frac (175719611873) (137438953472) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G011082FE.getD 2 dflt).l.hi = q11EdgeS005G011082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G011082FE.getD 2 dflt).l.hi = N3.frac (2811513789971) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G011082FE.getD 2 dflt).a.lo = q11EdgeS005G011082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G011082FE.getD 2 dflt).a.lo = N3.frac (687886689437) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G011082FE.getD 2 dflt).a.hi = q11EdgeS005G011082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G011082FE.getD 2 dflt).a.hi = N3.frac (343943344719) (274877906944) := hBridge569.trans hBridge558
  have hInt571 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-189900861144150000 : Int) * (2811513789971 : Int) * (20722653091931319988777910272 : Int) = (-33369305614634111115957478125 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) = N3.frac (-33369305614634111115957478125) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (1295165818245707499298619392 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-189900861144150000 : Int) * (175719611873 : Int) * (1295165818245707499298619392 : Int) = (-2085581600912406544030809375 : Int) * 150777145550319401 * 137438953472 := by decide +kernel
  have hBridge580 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) = N3.frac (-2085581600912406544030809375) (1295165818245707499298619392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-5902966331023142829 : Int) * (343943344719 : Int) * (8289061236772527995511164108800 : Int) = (-2030285983655743478001519870051 : Int) * 30155429110063880200 * 274877906944 := by decide +kernel
  have hBridge585 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi) = N3.frac (-2030285983655743478001519870051) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-5902966331023142829 : Int) * (687886689437 : Int) * (16578122473545055991022328217600 : Int) = (-4060571967305583989672016597273 : Int) * 30155429110063880200 * 549755813888 := by decide +kernel
  have hBridge590 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo) = N3.frac (-4060571967305583989672016597273) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-33369305614634111115957478125 : Int) * 8289061236772527995511164108800 + (-2030285983655743478001519870051 : Int) * 20722653091931319988777910272) * (8289061236772527995511164108800 : Int) = (-15378008229509387924384511120051 : Int) * 20722653091931319988777910272 * 8289061236772527995511164108800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi)) = N3.frac (-15378008229509387924384511120051) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (1295165818245707499298619392 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-2085581600912406544030809375 : Int) * 16578122473545055991022328217600 + (-4060571967305583989672016597273 : Int) * 1295165818245707499298619392) * (16578122473545055991022328217600 : Int) = (-30756016458984387753266376597273 : Int) * 1295165818245707499298619392 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo)) = N3.frac (-30756016458984387753266376597273) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G011082F03.g.lo = N3.frac (2068477492865) (549755813888) := by simp only [q11EdgeS005G011082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G011082F03.g.hi = N3.frac (2068477492881) (549755813888) := by simp only [q11EdgeS005G011082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G011082F03.l.lo = N3.frac (3332565636537) (2199023255552) := by simp only [q11EdgeS005G011082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G011082F03.l.hi = N3.frac (1666282818275) (1099511627776) := by simp only [q11EdgeS005G011082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G011082F03.a.lo = N3.frac (362929143121) (274877906944) := by simp only [q11EdgeS005G011082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G011082F03.a.hi = N3.frac (725858286243) (549755813888) := by simp only [q11EdgeS005G011082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G011082FE.getD 3 dflt).g.lo = q11EdgeS005G011082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G011082FE.getD 3 dflt).g.lo = N3.frac (2068477492865) (549755813888) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G011082FE.getD 3 dflt).g.hi = q11EdgeS005G011082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G011082FE.getD 3 dflt).g.hi = N3.frac (2068477492881) (549755813888) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G011082FE.getD 3 dflt).l.lo = q11EdgeS005G011082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G011082FE.getD 3 dflt).l.lo = N3.frac (3332565636537) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G011082FE.getD 3 dflt).l.hi = q11EdgeS005G011082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G011082FE.getD 3 dflt).l.hi = N3.frac (1666282818275) (1099511627776) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G011082FE.getD 3 dflt).a.lo = q11EdgeS005G011082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G011082FE.getD 3 dflt).a.lo = N3.frac (362929143121) (274877906944) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G011082FE.getD 3 dflt).a.hi = q11EdgeS005G011082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G011082FE.getD 3 dflt).a.hi = N3.frac (725858286243) (549755813888) := hBridge617.trans hBridge606
  have hInt619 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (10361326545965659994388955136 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-189900861144150000 : Int) * (1666282818275 : Int) * (10361326545965659994388955136 : Int) = (-19776783881257731439333828125 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge623 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) = N3.frac (-19776783881257731439333828125) (10361326545965659994388955136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-189900861144150000 : Int) * (3332565636537 : Int) * (20722653091931319988777910272 : Int) = (-39553567762361168428988034375 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) = N3.frac (-39553567762361168428988034375) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-5902966331023142829 : Int) * (725858286243 : Int) * (16578122473545055991022328217600 : Int) = (-4284717024786587898629754801447 : Int) * 30155429110063880200 * 549755813888 := by decide +kernel
  have hBridge633 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi) = N3.frac (-4284717024786587898629754801447) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-5902966331023142829 : Int) * (362929143121 : Int) * (8289061236772527995511164108800 : Int) = (-2142358512390342466149365829309 : Int) * 30155429110063880200 * 274877906944 := by decide +kernel
  have hBridge638 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo) = N3.frac (-2142358512390342466149365829309) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (10361326545965659994388955136 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-19776783881257731439333828125 : Int) * 16578122473545055991022328217600 + (-4284717024786587898629754801447 : Int) * 10361326545965659994388955136) * (16578122473545055991022328217600 : Int) = (-35927571234798958201563879801447 : Int) * 10361326545965659994388955136 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi)) = N3.frac (-35927571234798958201563879801447) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-39553567762361168428988034375 : Int) * 8289061236772527995511164108800 + (-2142358512390342466149365829309 : Int) * 20722653091931319988777910272) * (8289061236772527995511164108800 : Int) = (-17963785617334809837744579579309 : Int) * 20722653091931319988777910272 * 8289061236772527995511164108800 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo)) = N3.frac (-17963785617334809837744579579309) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G011082F04.g.lo = N3.frac (2956570148471) (549755813888) := by simp only [q11EdgeS005G011082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G011082F04.g.hi = N3.frac (2956570148475) (549755813888) := by simp only [q11EdgeS005G011082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G011082F04.l.lo = N3.frac (1879564335189) (1099511627776) := by simp only [q11EdgeS005G011082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G011082F04.l.hi = N3.frac (939782167595) (549755813888) := by simp only [q11EdgeS005G011082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G011082F04.a.lo = N3.frac (750524967285) (549755813888) := by simp only [q11EdgeS005G011082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G011082F04.a.hi = N3.frac (375262483643) (274877906944) := by simp only [q11EdgeS005G011082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G011082FE.getD 4 dflt).g.lo = q11EdgeS005G011082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G011082FE.getD 4 dflt).g.lo = N3.frac (2956570148471) (549755813888) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G011082FE.getD 4 dflt).g.hi = q11EdgeS005G011082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G011082FE.getD 4 dflt).g.hi = N3.frac (2956570148475) (549755813888) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G011082FE.getD 4 dflt).l.lo = q11EdgeS005G011082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G011082FE.getD 4 dflt).l.lo = N3.frac (1879564335189) (1099511627776) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G011082FE.getD 4 dflt).l.hi = q11EdgeS005G011082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G011082FE.getD 4 dflt).l.hi = N3.frac (939782167595) (549755813888) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G011082FE.getD 4 dflt).a.lo = q11EdgeS005G011082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G011082FE.getD 4 dflt).a.lo = N3.frac (750524967285) (549755813888) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G011082FE.getD 4 dflt).a.hi = q11EdgeS005G011082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G011082FE.getD 4 dflt).a.hi = N3.frac (375262483643) (274877906944) := hBridge665.trans hBridge654
  have hInt667 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-189900861144150000 : Int) * (939782167595 : Int) * (5180663272982829997194477568 : Int) = (-11154090182137899922113703125 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge671 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.hi) = N3.frac (-11154090182137899922113703125) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (10361326545965659994388955136 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-189900861144150000 : Int) * (1879564335189 : Int) * (10361326545965659994388955136 : Int) = (-22308180364263931040405896875 : Int) * 150777145550319401 * 1099511627776 := by decide +kernel
  have hBridge676 : (q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.lo) = N3.frac (-22308180364263931040405896875) (10361326545965659994388955136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-5902966331023142829 : Int) * (375262483643 : Int) * (8289061236772527995511164108800 : Int) = (-2215161806240751859322065246047 : Int) * 30155429110063880200 * 274877906944 := by decide +kernel
  have hBridge681 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.hi) = N3.frac (-2215161806240751859322065246047) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (3315624494709011198204465643520 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-5902966331023142829 : Int) * (750524967285 : Int) * (3315624494709011198204465643520 : Int) = (-886064722495120150462621469853 : Int) * 30155429110063880200 * 549755813888 := by decide +kernel
  have hBridge686 : (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.lo) = N3.frac (-886064722495120150462621469853) (3315624494709011198204465643520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-11154090182137899922113703125 : Int) * 8289061236772527995511164108800 + (-2215161806240751859322065246047 : Int) * 5180663272982829997194477568) * (8289061236772527995511164108800 : Int) = (-20061706097661391734703990246047 : Int) * 5180663272982829997194477568 * 8289061236772527995511164108800 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.hi)) = N3.frac (-20061706097661391734703990246047) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (10361326545965659994388955136 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (3315624494709011198204465643520 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (3315624494709011198204465643520 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-22308180364263931040405896875 : Int) * 3315624494709011198204465643520 + (-886064722495120150462621469853 : Int) * 10361326545965659994388955136) * (3315624494709011198204465643520 : Int) = (-8024682439059578083392508469853 : Int) * 10361326545965659994388955136 * 3315624494709011198204465643520 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.lo)) = N3.frac (-8024682439059578083392508469853) (3315624494709011198204465643520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G011082E0.g.lo = N3.frac (26573352419) (137438953472) := by simp only [q11EdgeS005G011082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G011082E0.g.hi = N3.frac (53146704839) (274877906944) := by simp only [q11EdgeS005G011082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G011082E0.l.lo = N3.frac (203942804685) (549755813888) := by simp only [q11EdgeS005G011082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G011082E0.l.hi = N3.frac (815771218741) (2199023255552) := by simp only [q11EdgeS005G011082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G011082E0.a.lo = N3.frac (373029772035) (549755813888) := by simp only [q11EdgeS005G011082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G011082E0.a.hi = N3.frac (93257443009) (137438953472) := by simp only [q11EdgeS005G011082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-189900861144150000 : Int) * (815771218741 : Int) * (20722653091931319988777910272 : Int) = (-9682228558470541073907196875 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) = N3.frac (-9682228558470541073907196875) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-189900861144150000 : Int) * (203942804685 : Int) * (5180663272982829997194477568 : Int) = (-2420557139614668067521421875 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge712 : (q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) = N3.frac (-2420557139614668067521421875) (5180663272982829997194477568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-5902966331023142829 : Int) * (93257443009 : Int) * (4144530618386263997755582054400 : Int) = (-550495546199436571035534532461 : Int) * 30155429110063880200 * 137438953472 := by decide +kernel
  have hBridge717 : (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi) = N3.frac (-550495546199436571035534532461) (4144530618386263997755582054400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (3315624494709011198204465643520 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-5902966331023142829 : Int) * (373029772035 : Int) * (3315624494709011198204465643520 : Int) = (-440396436958368663562222997403 : Int) * 30155429110063880200 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo) = N3.frac (-440396436958368663562222997403) (3315624494709011198204465643520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-9682228558470541073907196875 : Int) * 4144530618386263997755582054400 + (-550495546199436571035534532461 : Int) * 20722653091931319988777910272) * (4144530618386263997755582054400 : Int) = (-2486941257893544785816973907461 : Int) * 20722653091931319988777910272 * 4144530618386263997755582054400 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)) = N3.frac (-2486941257893544785816973907461) (4144530618386263997755582054400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (5180663272982829997194477568 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (3315624494709011198204465643520 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (3315624494709011198204465643520 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-2420557139614668067521421875 : Int) * 3315624494709011198204465643520 + (-440396436958368663562222997403 : Int) * 5180663272982829997194477568) * (3315624494709011198204465643520 : Int) = (-1989553006311756226775932997403 : Int) * 5180663272982829997194477568 * 3315624494709011198204465643520 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)) = N3.frac (-1989553006311756226775932997403) (3315624494709011198204465643520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G011082E2.g.lo = N3.frac (-147119519569) (549755813888) := by simp only [q11EdgeS005G011082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G011082E2.g.hi = N3.frac (-294239039133) (1099511627776) := by simp only [q11EdgeS005G011082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G011082E2.l.lo = N3.frac (990527388817) (2199023255552) := by simp only [q11EdgeS005G011082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G011082E2.l.hi = N3.frac (990527388819) (2199023255552) := by simp only [q11EdgeS005G011082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G011082E2.a.lo = N3.frac (-844871254203) (1099511627776) := by simp only [q11EdgeS005G011082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G011082E2.a.hi = N3.frac (-844871254201) (1099511627776) := by simp only [q11EdgeS005G011082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-189900861144150000 : Int) * (990527388819 : Int) * (20722653091931319988777910272 : Int) = (-11756375257724649766078678125 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.hi) = N3.frac (-11756375257724649766078678125) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-189900861144150000 : Int) * (990527388817 : Int) * (20722653091931319988777910272 : Int) = (-11756375257700912158435659375 : Int) * 150777145550319401 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.lo) = N3.frac (-11756375257700912158435659375) (20722653091931319988777910272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-5902966331023142829 : Int) * (-844871254201 : Int) * (33156244947090111982044656435200 : Int) = (4987246567597798017493989274629 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.hi) = N3.frac (4987246567597798017493989274629) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (30155429110063880200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-5902966331023142829 : Int) * (-844871254203 : Int) * (33156244947090111982044656435200 : Int) = (4987246567609603950156035560287 : Int) * 30155429110063880200 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.lo) = N3.frac (4987246567609603950156035560287) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-11756375257724649766078678125 : Int) * 33156244947090111982044656435200 + (4987246567597798017493989274629 : Int) * 20722653091931319988777910272) * (33156244947090111982044656435200 : Int) = (-13822953844761641608231895725371 : Int) * 20722653091931319988777910272 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.hi)) = N3.frac (-13822953844761641608231895725371) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (20722653091931319988777910272 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-11756375257700912158435659375 : Int) * 33156244947090111982044656435200 + (4987246567609603950156035560287 : Int) * 20722653091931319988777910272) * (33156244947090111982044656435200 : Int) = (-13822953844711855503341019439713 : Int) * 20722653091931319988777910272 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.lo)) = N3.frac (-13822953844711855503341019439713) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
  have hBridge769 : (3000000000000 : Rat) = N3.frac (3000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3000000000000 : Int)
  have hBridge770 : (denominator : Rat) = (3000000000000 : Rat) := by simp only [denominator, Nat.cast_ofNat]
  have hBridge771 : (denominator : Rat) = N3.frac (3000000000000) (1) := hBridge770.trans hBridge769
  have hInt772 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt773 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt774 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt775 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt776 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge777 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge4).trans (N3.div hInt772 hInt775 hInt773 hInt774 hInt776)
  have hBridge778 : (28 : Rat) = N3.frac (28) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (28 : Int)
  have hBridge779 : ((pinnedMassUnits.getD 0 0 : Nat) : Rat) = (28 : Rat) := by rfl
  have hBridge780 : ((pinnedMassUnits.getD 0 0 : Nat) : Rat) = N3.frac (28) (1) := hBridge779.trans hBridge778
  have hInt781 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt782 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt783 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt784 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt785 : (28 : Int) * 1 * (750000000000 : Int) = (7 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge786 : (((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (7) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge780 hBridge771).trans (N3.div hInt781 hInt784 hInt782 hInt783 hInt785)
  have hInt787 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt788 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt789 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt790 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt791 : (7 : Int) * 8 * (93750000000 : Int) = (7 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge792 : ((((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (7) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge786 hBridge777).trans (N3.div hInt787 hInt790 hInt788 hInt789 hInt791)
  have hBridge793 : (q11RhoPQ 0) = ((((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge794 : (q11RhoPQ 0) = N3.frac (7) (93750000000) := hBridge793.trans hBridge792
  have hInt795 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-14607824725766343107492347794321 : Int) * 6631248989418022396408931287040 - (-2427268736759396746268870522757 : Int) * 33156244947090111982044656435200) * (4144530618386263997755582054400 : Int) = (-308935130246169922018499397567 : Int) * 33156244947090111982044656435200 * 6631248989418022396408931287040 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))) = N3.frac (-308935130246169922018499397567) (4144530618386263997755582054400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (1657812247354505599102232821760 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-14607824725716557002601471508663 : Int) * 33156244947090111982044656435200 - (-12136343683979700439036133899443 : Int) * 33156244947090111982044656435200) * (1657812247354505599102232821760 : Int) = (-123574052086842828178266880461 : Int) * 33156244947090111982044656435200 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))) = N3.frac (-123574052086842828178266880461) (1657812247354505599102232821760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (129516581824570749929861939200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-308935130246169922018499397567 : Int) * (129516581824570749929861939200000000000000 : Int) = (-720848637241063151376498594323 : Int) * 93750000000 * 4144530618386263997755582054400 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)))) = N3.frac (-720848637241063151376498594323) (129516581824570749929861939200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (1657812247354505599102232821760 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (51806632729828299971944775680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-123574052086842828178266880461 : Int) * (51806632729828299971944775680000000000000 : Int) = (-288339454869299932415956054409 : Int) * 93750000000 * 1657812247354505599102232821760 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)))) = N3.frac (-288339454869299932415956054409) (51806632729828299971944775680000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (129516581824570749929861939200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (129516581824570749929861939200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 129516581824570749929861939200000000000000 + (-720848637241063151376498594323 : Int) * 1) * (129516581824570749929861939200000000000000 : Int) = (-720848637241063151376498594323 : Int) * 1 * 129516581824570749929861939200000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) = N3.frac (-720848637241063151376498594323) (129516581824570749929861939200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (51806632729828299971944775680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (51806632729828299971944775680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 51806632729828299971944775680000000000000 + (-288339454869299932415956054409 : Int) * 1) * (51806632729828299971944775680000000000000 : Int) = (-288339454869299932415956054409 : Int) * 1 * 51806632729828299971944775680000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) = N3.frac (-288339454869299932415956054409) (51806632729828299971944775680000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
  have hBridge829 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge830 : ((pinnedMassUnits.getD 1 0 : Nat) : Rat) = (0 : Rat) := by rfl
  have hBridge831 : ((pinnedMassUnits.getD 1 0 : Nat) : Rat) = N3.frac (0) (1) := hBridge830.trans hBridge829
  have hInt832 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt833 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt834 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt835 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt836 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge837 : (((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge831 hBridge771).trans (N3.div hInt832 hInt835 hInt833 hInt834 hInt836)
  have hInt838 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt839 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt840 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt841 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt842 : (0 : Int) * 8 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge843 : ((((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge837 hBridge777).trans (N3.div hInt838 hInt841 hInt839 hInt840 hInt842)
  have hBridge844 : (q11RhoPQ 1) = ((((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge845 : (q11RhoPQ 1) = N3.frac (0) (1) := hBridge844.trans hBridge843
  have hInt846 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-12136343683979700439036133899443 : Int) * 33156244947090111982044656435200 - (-9880367969264985702051332726889 : Int) * 33156244947090111982044656435200) * (16578122473545055991022328217600 : Int) = (-1127987857357357368492400586277 : Int) * 33156244947090111982044656435200 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))) = N3.frac (-1127987857357357368492400586277) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-2427268736759396746268870522757 : Int) * 33156244947090111982044656435200 - (-9880367974100273507774789012547 : Int) * 6631248989418022396408931287040) * (16578122473545055991022328217600 : Int) = (-1127987854848355111784781800619 : Int) * 6631248989418022396408931287040 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))) = N3.frac (-1127987854848355111784781800619) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-1127987857357357368492400586277 : Int) * (1 : Int) = (0 : Int) * 1 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-1127987854848355111784781800619 : Int) * (1 : Int) = (0 : Int) * 1 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (129516581824570749929861939200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (129516581824570749929861939200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-720848637241063151376498594323 : Int) * 1 + (0 : Int) * 129516581824570749929861939200000000000000) * (129516581824570749929861939200000000000000 : Int) = (-720848637241063151376498594323 : Int) * 129516581824570749929861939200000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))))) = N3.frac (-720848637241063151376498594323) (129516581824570749929861939200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (51806632729828299971944775680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (51806632729828299971944775680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-288339454869299932415956054409 : Int) * 1 + (0 : Int) * 51806632729828299971944775680000000000000) * (51806632729828299971944775680000000000000 : Int) = (-288339454869299932415956054409 : Int) * 51806632729828299971944775680000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))))) = N3.frac (-288339454869299932415956054409) (51806632729828299971944775680000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
  have hBridge880 : (107702656325 : Rat) = N3.frac (107702656325) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (107702656325 : Int)
  have hBridge881 : ((pinnedMassUnits.getD 2 0 : Nat) : Rat) = (107702656325 : Rat) := by rfl
  have hBridge882 : ((pinnedMassUnits.getD 2 0 : Nat) : Rat) = N3.frac (107702656325) (1) := hBridge881.trans hBridge880
  have hInt883 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt884 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt885 : (120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt886 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt887 : (107702656325 : Int) * 1 * (120000000000 : Int) = (4308106253 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge888 : (((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (4308106253) (120000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge882 hBridge771).trans (N3.div hInt883 hInt886 hInt884 hInt885 hInt887)
  have hInt889 : (120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt890 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt891 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt892 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt893 : (4308106253 : Int) * 8 * (15000000000 : Int) = (4308106253 : Int) * 120000000000 * (1 : Int) := by decide +kernel
  have hBridge894 : ((((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (4308106253) (15000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge888 hBridge777).trans (N3.div hInt889 hInt892 hInt890 hInt891 hInt893)
  have hBridge895 : (q11RhoPQ 2) = ((((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge896 : (q11RhoPQ 2) = N3.frac (4308106253) (15000000000) := hBridge895.trans hBridge894
  have hInt897 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-9880367974100273507774789012547 : Int) * 6631248989418022396408931287040 - (-1585327832551830402553184475867 : Int) * 33156244947090111982044656435200) * (8289061236772527995511164108800 : Int) = (-488432202835280373752216658303 : Int) * 33156244947090111982044656435200 * 6631248989418022396408931287040 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo))) = N3.frac (-488432202835280373752216658303) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-9880367969264985702051332726889 : Int) * 33156244947090111982044656435200 - (-7926639206695027128069863664993 : Int) * 33156244947090111982044656435200) * (4144530618386263997755582054400 : Int) = (-244216095321244821747683632737 : Int) * 33156244947090111982044656435200 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi))) = N3.frac (-244216095321244821747683632737) (4144530618386263997755582054400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (41445306183862639977555820544000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-488432202835280373752216658303 : Int) * (41445306183862639977555820544000000000000 : Int) = (-701405942400411902390033886081972889553 : Int) * 15000000000 * 8289061236772527995511164108800 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)))) = N3.frac (-701405942400411902390033886081972889553) (41445306183862639977555820544000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (20722653091931319988777910272000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-244216095321244821747683632737 : Int) * (20722653091931319988777910272000000000000 : Int) = (-350702962445566286771688748820008401487 : Int) * 15000000000 * 4144530618386263997755582054400 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)))) = N3.frac (-350702962445566286771688748820008401487) (20722653091931319988777910272000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (129516581824570749929861939200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (41445306183862639977555820544000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (1036132654596565999438895513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-720848637241063151376498594323 : Int) * 41445306183862639977555820544000000000000 + (-701405942400411902390033886081972889553 : Int) * 129516581824570749929861939200000000000000) * (1036132654596565999438895513600000000000000 : Int) = (-17535148565777086657679352363061310993409 : Int) * 129516581824570749929861939200000000000000 * 41445306183862639977555820544000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo))))) = N3.frac (-17535148565777086657679352363061310993409) (1036132654596565999438895513600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (51806632729828299971944775680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (20722653091931319988777910272000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (103613265459656599943889551360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-288339454869299932415956054409 : Int) * 20722653091931319988777910272000000000000 + (-350702962445566286771688748820008401487 : Int) * 51806632729828299971944775680000000000000) * (103613265459656599943889551360000000000000 : Int) = (-1753514812804510343597043608931954116253 : Int) * 51806632729828299971944775680000000000000 * 20722653091931319988777910272000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi))))) = N3.frac (-1753514812804510343597043608931954116253) (103613265459656599943889551360000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
  have hBridge931 : (206939134529 : Rat) = N3.frac (206939134529) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (206939134529 : Int)
  have hBridge932 : ((pinnedMassUnits.getD 3 0 : Nat) : Rat) = (206939134529 : Rat) := by rfl
  have hBridge933 : ((pinnedMassUnits.getD 3 0 : Nat) : Rat) = N3.frac (206939134529) (1) := hBridge932.trans hBridge931
  have hInt934 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt935 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt936 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt937 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt938 : (206939134529 : Int) * 1 * (3000000000000 : Int) = (206939134529 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge939 : (((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (206939134529) (3000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge933 hBridge771).trans (N3.div hInt934 hInt937 hInt935 hInt936 hInt938)
  have hInt940 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt941 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt942 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt943 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt944 : (206939134529 : Int) * 8 * (375000000000 : Int) = (206939134529 : Int) * 3000000000000 * (1 : Int) := by decide +kernel
  have hBridge945 : ((((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (206939134529) (375000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge939 hBridge777).trans (N3.div hInt940 hInt943 hInt941 hInt942 hInt944)
  have hBridge946 : (q11RhoPQ 3) = ((((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge947 : (q11RhoPQ 3) = N3.frac (206939134529) (375000000000) := hBridge946.trans hBridge945
  have hInt948 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-7926639206695027128069863664993 : Int) * 16578122473545055991022328217600 - (-3180278227030398229277581397073 : Int) * 33156244947090111982044656435200) * (33156244947090111982044656435200 : Int) = (-1566082752634230669514700870847 : Int) * 33156244947090111982044656435200 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo))) = N3.frac (-1566082752634230669514700870847) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-1585327832551830402553184475867 : Int) * 8289061236772527995511164108800 - (-1590139113589363420733358519951 : Int) * 6631248989418022396408931287040) * (33156244947090111982044656435200 : Int) = (-1566082708401698329832488299531 : Int) * 6631248989418022396408931287040 * 8289061236772527995511164108800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi))) = N3.frac (-1566082708401698329832488299531) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-1566082752634230669514700870847 : Int) * (4144530618386263997755582054400000000000000 : Int) = (-108027936476973896549706807551800262392021 : Int) * 375000000000 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)))) = N3.frac (-108027936476973896549706807551800262392021) (4144530618386263997755582054400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-1566082708401698329832488299531 : Int) * (4144530618386263997755582054400000000000000 : Int) = (-108027933425826576416426636750488018868633 : Int) * 375000000000 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)))) = N3.frac (-108027933425826576416426636750488018868633) (4144530618386263997755582054400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (1036132654596565999438895513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-17535148565777086657679352363061310993409 : Int) * 4144530618386263997755582054400000000000000 + (-108027936476973896549706807551800262392021 : Int) * 1036132654596565999438895513600000000000000) * (4144530618386263997755582054400000000000000 : Int) = (-178168530740082243180424217004045506365657 : Int) * 1036132654596565999438895513600000000000000 * 4144530618386263997755582054400000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo))))) = N3.frac (-178168530740082243180424217004045506365657) (4144530618386263997755582054400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (103613265459656599943889551360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-1753514812804510343597043608931954116253 : Int) * 4144530618386263997755582054400000000000000 + (-108027933425826576416426636750488018868633 : Int) * 103613265459656599943889551360000000000000) * (4144530618386263997755582054400000000000000 : Int) = (-178168525938006990160308381107766183518753 : Int) * 103613265459656599943889551360000000000000 * 4144530618386263997755582054400000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi))))) = N3.frac (-178168525938006990160308381107766183518753) (4144530618386263997755582054400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
  have hBridge982 : (260854191850 : Rat) = N3.frac (260854191850) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (260854191850 : Int)
  have hBridge983 : ((pinnedMassUnits.getD 4 0 : Nat) : Rat) = (260854191850 : Rat) := by rfl
  have hBridge984 : ((pinnedMassUnits.getD 4 0 : Nat) : Rat) = N3.frac (260854191850) (1) := hBridge983.trans hBridge982
  have hInt985 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt986 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt987 : (60000000000 : Int) ≠ 0 := by decide +kernel
  have hInt988 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt989 : (260854191850 : Int) * 1 * (60000000000 : Int) = (5217083837 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge990 : (((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (5217083837) (60000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge984 hBridge771).trans (N3.div hInt985 hInt988 hInt986 hInt987 hInt989)
  have hInt991 : (60000000000 : Int) ≠ 0 := by decide +kernel
  have hInt992 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt993 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt994 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt995 : (5217083837 : Int) * 8 * (7500000000 : Int) = (5217083837 : Int) * 60000000000 * (1 : Int) := by decide +kernel
  have hBridge996 : ((((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (5217083837) (7500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge990 hBridge777).trans (N3.div hInt991 hInt994 hInt992 hInt993 hInt995)
  have hBridge997 : (q11RhoPQ 4) = ((((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge998 : (q11RhoPQ 4) = N3.frac (5217083837) (7500000000) := hBridge997.trans hBridge996
  have hInt999 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-1590139113589363420733358519951 : Int) * 33156244947090111982044656435200 - (-5253426778833654930079145485461 : Int) * 8289061236772527995511164108800) * (33156244947090111982044656435200 : Int) = (-1107129675523798752854288594343 : Int) * 8289061236772527995511164108800 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo))) = N3.frac (-1107129675523798752854288594343) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-3180278227030398229277581397073 : Int) * 33156244947090111982044656435200 - (-5253426778978391465542096771119 : Int) * 16578122473545055991022328217600) * (33156244947090111982044656435200 : Int) = (-1107129675082404993013066023027 : Int) * 16578122473545055991022328217600 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi))) = N3.frac (-1107129675082404993013066023027) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (82890612367725279955111641088000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-1107129675523798752854288594343 : Int) * (82890612367725279955111641088000000000000 : Int) = (-1925329445212754994118955547226771644697 : Int) * 7500000000 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo)))) = N3.frac (-1925329445212754994118955547226771644697) (82890612367725279955111641088000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (82890612367725279955111641088000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-1107129675082404993013066023027 : Int) * (82890612367725279955111641088000000000000 : Int) = (-1925329444445158910712188226182677171533 : Int) * 7500000000 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi)))) = N3.frac (-1925329444445158910712188226182677171533) (82890612367725279955111641088000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (82890612367725279955111641088000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-178168530740082243180424217004045506365657 : Int) * 82890612367725279955111641088000000000000 + (-1925329445212754994118955547226771644697 : Int) * 4144530618386263997755582054400000000000000) * (4144530618386263997755582054400000000000000 : Int) = (-274435003000719992886371994365384088600507 : Int) * 4144530618386263997755582054400000000000000 * 82890612367725279955111641088000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo))))) = N3.frac (-274435003000719992886371994365384088600507) (4144530618386263997755582054400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (82890612367725279955111641088000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-178168525938006990160308381107766183518753 : Int) * 82890612367725279955111641088000000000000 + (-1925329444445158910712188226182677171533 : Int) * 4144530618386263997755582054400000000000000) * (4144530618386263997755582054400000000000000 : Int) = (-274434998160264935695917792416900042095403 : Int) * 4144530618386263997755582054400000000000000 * 82890612367725279955111641088000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi))))) = N3.frac (-274434998160264935695917792416900042095403) (4144530618386263997755582054400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
  have hBridge1033 : (321658806124 : Rat) = N3.frac (321658806124) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (321658806124 : Int)
  have hBridge1034 : ((pinnedMassUnits.getD 5 0 : Nat) : Rat) = (321658806124 : Rat) := by rfl
  have hBridge1035 : ((pinnedMassUnits.getD 5 0 : Nat) : Rat) = N3.frac (321658806124) (1) := hBridge1034.trans hBridge1033
  have hInt1036 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1037 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1038 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1039 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1040 : (321658806124 : Int) * 1 * (750000000000 : Int) = (80414701531 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1041 : (((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (80414701531) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1035 hBridge771).trans (N3.div hInt1036 hInt1039 hInt1037 hInt1038 hInt1040)
  have hInt1042 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1043 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt1044 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1045 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1046 : (80414701531 : Int) * 8 * (93750000000 : Int) = (80414701531 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge1047 : ((((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (80414701531) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1041 hBridge777).trans (N3.div hInt1042 hInt1045 hInt1043 hInt1044 hInt1046)
  have hBridge1048 : (q11RhoPQ 5) = ((((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1049 : (q11RhoPQ 5) = N3.frac (80414701531) (93750000000) := hBridge1048.trans hBridge1047
  have hInt1050 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-5253426778978391465542096771119 : Int) * 16578122473545055991022328217600 - (-2324816028902133270641067639609 : Int) * 33156244947090111982044656435200) * (33156244947090111982044656435200 : Int) = (-603794721174124924259961491901 : Int) * 33156244947090111982044656435200 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo))) = N3.frac (-603794721174124924259961491901) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-5253426778833654930079145485461 : Int) * 8289061236772527995511164108800 - (-1162408014491998290714875391219 : Int) * 33156244947090111982044656435200) * (6631248989418022396408931287040 : Int) = (-120758944173132353443928784117 : Int) * 33156244947090111982044656435200 * 8289061236772527995511164108800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi))) = N3.frac (-120758944173132353443928784117) (6631248989418022396408931287040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (1036132654596565999438895513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-603794721174124924259961491901 : Int) * (1036132654596565999438895513600000000000000 : Int) = (-16184657429736873888157594808257462933477 : Int) * 93750000000 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo)))) = N3.frac (-16184657429736873888157594808257462933477) (1036132654596565999438895513600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (207226530919313199887779102720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-120758944173132353443928784117 : Int) * (207226530919313199887779102720000000000000 : Int) = (-3236931484293709930517711039596096127709 : Int) * 93750000000 * 6631248989418022396408931287040 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi)))) = N3.frac (-3236931484293709930517711039596096127709) (207226530919313199887779102720000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (1036132654596565999438895513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (828906123677252799551116410880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-274435003000719992886371994365384088600507 : Int) * 1036132654596565999438895513600000000000000 + (-16184657429736873888157594808257462933477 : Int) * 4144530618386263997755582054400000000000000) * (828906123677252799551116410880000000000000 : Int) = (-67834726543933497687800474719682788066883 : Int) * 4144530618386263997755582054400000000000000 * 1036132654596565999438895513600000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo))))) = N3.frac (-67834726543933497687800474719682788066883) (828906123677252799551116410880000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (207226530919313199887779102720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-274434998160264935695917792416900042095403 : Int) * 207226530919313199887779102720000000000000 + (-3236931484293709930517711039596096127709 : Int) * 4144530618386263997755582054400000000000000) * (4144530618386263997755582054400000000000000 : Int) = (-339173627846139134306272013208821964649583 : Int) * 4144530618386263997755582054400000000000000 * 207226530919313199887779102720000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi))))) = N3.frac (-339173627846139134306272013208821964649583) (4144530618386263997755582054400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
  have hBridge1084 : (374999999996 : Rat) = N3.frac (374999999996) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (374999999996 : Int)
  have hBridge1085 : ((pinnedMassUnits.getD 6 0 : Nat) : Rat) = (374999999996 : Rat) := by rfl
  have hBridge1086 : ((pinnedMassUnits.getD 6 0 : Nat) : Rat) = N3.frac (374999999996) (1) := hBridge1085.trans hBridge1084
  have hInt1087 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1088 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1089 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1090 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1091 : (374999999996 : Int) * 1 * (750000000000 : Int) = (93749999999 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1092 : (((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (93749999999) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1086 hBridge771).trans (N3.div hInt1087 hInt1090 hInt1088 hInt1089 hInt1091)
  have hInt1093 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1094 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt1095 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1096 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1097 : (93749999999 : Int) * 8 * (93750000000 : Int) = (93749999999 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge1098 : ((((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (93749999999) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1092 hBridge777).trans (N3.div hInt1093 hInt1096 hInt1094 hInt1095 hInt1097)
  have hBridge1099 : (q11RhoPQ 6) = ((((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1100 : (q11RhoPQ 6) = N3.frac (93749999999) (93750000000) := hBridge1099.trans hBridge1098
  have hInt1101 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-1162408014491998290714875391219 : Int) * 33156244947090111982044656435200 - (-4558276078087349569727512378203 : Int) * 8289061236772527995511164108800) * (33156244947090111982044656435200 : Int) = (-91355979880643593131989186673 : Int) * 8289061236772527995511164108800 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo))) = N3.frac (-91355979880643593131989186673) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-2324816028902133270641067639609 : Int) * 33156244947090111982044656435200 - (-4558276078687848171936423663861 : Int) * 16578122473545055991022328217600) * (33156244947090111982044656435200 : Int) = (-91355979116418369345711615357 : Int) * 16578122473545055991022328217600 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi))) = N3.frac (-91355979116418369345711615357) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (1036132654596565999438895513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (-91355979880643593131989186673 : Int) * (1036132654596565999438895513600000000000000 : Int) = (-2854874371239660292081114219153920271109 : Int) * 93750000000 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo)))) = N3.frac (-2854874371239660292081114219153920271109) (1036132654596565999438895513600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (1036132654596565999438895513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (-91355979116418369345711615357 : Int) * (1036132654596565999438895513600000000000000 : Int) = (-2854874347357622049014681856791012794881 : Int) * 93750000000 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi)))) = N3.frac (-2854874347357622049014681856791012794881) (1036132654596565999438895513600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (828906123677252799551116410880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (1036132654596565999438895513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-67834726543933497687800474719682788066883 : Int) * 1036132654596565999438895513600000000000000 + (-2854874371239660292081114219153920271109 : Int) * 828906123677252799551116410880000000000000) * (4144530618386263997755582054400000000000000 : Int) = (-350593130204626129607326830475029621418851 : Int) * 828906123677252799551116410880000000000000 * 1036132654596565999438895513600000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo))))) = N3.frac (-350593130204626129607326830475029621418851) (4144530618386263997755582054400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (1036132654596565999438895513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-339173627846139134306272013208821964649583 : Int) * 1036132654596565999438895513600000000000000 + (-2854874347357622049014681856791012794881 : Int) * 4144530618386263997755582054400000000000000) * (4144530618386263997755582054400000000000000 : Int) = (-350593125235569622502330740635986015829107 : Int) * 4144530618386263997755582054400000000000000 * 1036132654596565999438895513600000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi))))) = N3.frac (-350593125235569622502330740635986015829107) (4144530618386263997755582054400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
  have hBridge1135 : (374999999996 : Rat) = N3.frac (374999999996) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (374999999996 : Int)
  have hBridge1136 : ((pinnedMassUnits.getD 7 0 : Nat) : Rat) = (374999999996 : Rat) := by rfl
  have hBridge1137 : ((pinnedMassUnits.getD 7 0 : Nat) : Rat) = N3.frac (374999999996) (1) := hBridge1136.trans hBridge1135
  have hInt1138 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1139 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1140 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1141 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1142 : (374999999996 : Int) * 1 * (750000000000 : Int) = (93749999999 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1143 : (((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (93749999999) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1137 hBridge771).trans (N3.div hInt1138 hInt1141 hInt1139 hInt1140 hInt1142)
  have hInt1144 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1145 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt1146 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1147 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1148 : (93749999999 : Int) * 8 * (93750000000 : Int) = (93749999999 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge1149 : ((((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (93749999999) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1143 hBridge777).trans (N3.div hInt1144 hInt1147 hInt1145 hInt1146 hInt1148)
  have hBridge1150 : (q11RhoPQ 7) = ((((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1151 : (q11RhoPQ 7) = N3.frac (93749999999) (93750000000) := hBridge1150.trans hBridge1149
  have hInt1152 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-4558276078687848171936423663861 : Int) * 33156244947090111982044656435200 - (-4952651216576924150128716127059 : Int) * 33156244947090111982044656435200) * (16578122473545055991022328217600 : Int) = (197187568944537989096146231599 : Int) * 33156244947090111982044656435200 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))) = N3.frac (197187568944537989096146231599) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-4558276078087349569727512378203 : Int) * 33156244947090111982044656435200 - (-4952651235180024388803047412717 : Int) * 33156244947090111982044656435200) * (16578122473545055991022328217600 : Int) = (197187578546337409537767517257 : Int) * 33156244947090111982044656435200 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))) = N3.frac (197187578546337409537767517257) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (518066327298282999719447756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (197187568944537989096146231599 : Int) * (518066327298282999719447756800000000000000 : Int) = (6162111529451082969606390407770034589467 : Int) * 93750000000 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo)))) = N3.frac (6162111529451082969606390407770034589467) (518066327298282999719447756800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (518066327298282999719447756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (197187578546337409537767517257 : Int) * (518066327298282999719447756800000000000000 : Int) = (6162111829507314855206455777768660827581 : Int) * 93750000000 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi)))) = N3.frac (6162111829507314855206455777768660827581) (518066327298282999719447756800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (518066327298282999719447756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (828906123677252799551116410880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-350593130204626129607326830475029621418851 : Int) * 518066327298282999719447756800000000000000 + (6162111529451082969606390407770034589467 : Int) * 4144530618386263997755582054400000000000000) * (828906123677252799551116410880000000000000 : Int) = (-60259247593803493170095141442573868940623 : Int) * 4144530618386263997755582054400000000000000 * 518066327298282999719447756800000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))))) = N3.frac (-60259247593803493170095141442573868940623) (828906123677252799551116410880000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (518066327298282999719447756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-350593125235569622502330740635986015829107 : Int) * 518066327298282999719447756800000000000000 + (6162111829507314855206455777768660827581 : Int) * 4144530618386263997755582054400000000000000) * (4144530618386263997755582054400000000000000 : Int) = (-301296230599511103660679094413836729208459 : Int) * 4144530618386263997755582054400000000000000 * 518066327298282999719447756800000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))))) = N3.frac (-301296230599511103660679094413836729208459) (4144530618386263997755582054400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
  have hBridge1186 : (2334546252656 : Rat) = N3.frac (2334546252656) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2334546252656 : Int)
  have hBridge1187 : ((frequencyMassUnits.getD 0 0 : Nat) : Rat) = (2334546252656 : Rat) := by rfl
  have hBridge1188 : ((frequencyMassUnits.getD 0 0 : Nat) : Rat) = N3.frac (2334546252656) (1) := hBridge1187.trans hBridge1186
  have hInt1189 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1190 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1191 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1192 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1193 : (2334546252656 : Int) * 1 * (187500000000 : Int) = (145909140791 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1194 : (((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (145909140791) (187500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1188 hBridge771).trans (N3.div hInt1189 hInt1192 hInt1190 hInt1191 hInt1193)
  have hInt1195 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1196 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1197 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1198 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1199 : (145909140791 : Int) * 1 * (187500000000 : Int) = (145909140791 : Int) * 187500000000 * (1 : Int) := by decide +kernel
  have hBridge1200 : ((((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (145909140791) (187500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1194 hBridge2).trans (N3.div hInt1195 hInt1198 hInt1196 hInt1197 hInt1199)
  have hBridge1201 : (q11RhoFQ 0) = ((((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1202 : (q11RhoFQ 0) = N3.frac (145909140791) (187500000000) := hBridge1201.trans hBridge1200
  have hInt1203 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-6027086676567186838397654424387 : Int) * 33156244947090111982044656435200 - (-30485809492402634990911211118591 : Int) * 4144530618386263997755582054400) * (6631248989418022396408931287040 : Int) = (-3546176784026971943254004855301 : Int) * 4144530618386263997755582054400 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo))) = N3.frac (-3546176784026971943254004855301) (6631248989418022396408931287040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-24108346706243854301145179554719 : Int) * 33156244947090111982044656435200 - (-30485809492471411181916502404249 : Int) * 16578122473545055991022328217600) * (33156244947090111982044656435200 : Int) = (-17730883920016297420373856705189 : Int) * 16578122473545055991022328217600 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi))) = N3.frac (-17730883920016297420373856705189) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (414453061838626399775558205440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-3546176784026971943254004855301 : Int) * (414453061838626399775558205440000000000000 : Int) = (-172473202550122349736551819035570397227697 : Int) * 187500000000 * 6631248989418022396408931287040 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo)))) = N3.frac (-172473202550122349736551819035570397227697) (414453061838626399775558205440000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (2072265309193131998877791027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-17730883920016297420373856705189 : Int) * (2072265309193131998877791027200000000000000 : Int) = (-862366012744845307774619723284360393754833 : Int) * 187500000000 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi)))) = N3.frac (-862366012744845307774619723284360393754833) (2072265309193131998877791027200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (414453061838626399775558205440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (414453061838626399775558205440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 414453061838626399775558205440000000000000 + (-172473202550122349736551819035570397227697 : Int) * 1) * (414453061838626399775558205440000000000000 : Int) = (-172473202550122349736551819035570397227697 : Int) * 1 * 414453061838626399775558205440000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo))))) = N3.frac (-172473202550122349736551819035570397227697) (414453061838626399775558205440000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (2072265309193131998877791027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (2072265309193131998877791027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 2072265309193131998877791027200000000000000 + (-862366012744845307774619723284360393754833 : Int) * 1) * (2072265309193131998877791027200000000000000 : Int) = (-862366012744845307774619723284360393754833 : Int) * 1 * 2072265309193131998877791027200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi))))) = N3.frac (-862366012744845307774619723284360393754833) (2072265309193131998877791027200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
  have hBridge1237 : (652078675810 : Rat) = N3.frac (652078675810) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (652078675810 : Int)
  have hBridge1238 : ((frequencyMassUnits.getD 1 0 : Nat) : Rat) = (652078675810 : Rat) := by rfl
  have hBridge1239 : ((frequencyMassUnits.getD 1 0 : Nat) : Rat) = N3.frac (652078675810) (1) := hBridge1238.trans hBridge1237
  have hInt1240 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1241 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1242 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1243 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1244 : (652078675810 : Int) * 1 * (300000000000 : Int) = (65207867581 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1245 : (((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (65207867581) (300000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1239 hBridge771).trans (N3.div hInt1240 hInt1243 hInt1241 hInt1242 hInt1244)
  have hInt1246 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1247 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1248 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1249 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1250 : (65207867581 : Int) * 1 * (300000000000 : Int) = (65207867581 : Int) * 300000000000 * (1 : Int) := by decide +kernel
  have hBridge1251 : ((((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (65207867581) (300000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1245 hBridge2).trans (N3.div hInt1246 hInt1249 hInt1247 hInt1248 hInt1250)
  have hBridge1252 : (q11RhoFQ 1) = ((((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1253 : (q11RhoFQ 1) = N3.frac (65207867581) (300000000000) := hBridge1252.trans hBridge1251
  have hInt1254 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-15378008229509387924384511120051 : Int) * 16578122473545055991022328217600 - (-24108346706243854301145179554719 : Int) * 8289061236772527995511164108800) * (16578122473545055991022328217600 : Int) = (-6647669752774921547623842685383 : Int) * 8289061236772527995511164108800 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo))) = N3.frac (-6647669752774921547623842685383) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (663124898941802239640893128704 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-30756016458984387753266376597273 : Int) * 4144530618386263997755582054400 - (-6027086676567186838397654424387 : Int) * 16578122473545055991022328217600) * (663124898941802239640893128704 : Int) = (-265906790108625615987030355989 : Int) * 16578122473545055991022328217600 * 4144530618386263997755582054400 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi))) = N3.frac (-265906790108625615987030355989) (663124898941802239640893128704) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (1657812247354505599102232821760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-6647669752774921547623842685383 : Int) * (1657812247354505599102232821760000000000000 : Int) = (-144493456320388697191706373008943369422841 : Int) * 300000000000 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo)))) = N3.frac (-144493456320388697191706373008943369422841) (1657812247354505599102232821760000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (663124898941802239640893128704 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (66312489894180223964089312870400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-265906790108625615987030355989 : Int) * (66312489894180223964089312870400000000000 : Int) = (-5779738252764006591062277355586000764203 : Int) * 300000000000 * 663124898941802239640893128704 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi)))) = N3.frac (-5779738252764006591062277355586000764203) (66312489894180223964089312870400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (414453061838626399775558205440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (1657812247354505599102232821760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (1657812247354505599102232821760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-172473202550122349736551819035570397227697 : Int) * 1657812247354505599102232821760000000000000 + (-144493456320388697191706373008943369422841 : Int) * 414453061838626399775558205440000000000000) * (1657812247354505599102232821760000000000000 : Int) = (-834386266520878096137913649151224958333629 : Int) * 414453061838626399775558205440000000000000 * 1657812247354505599102232821760000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo))))) = N3.frac (-834386266520878096137913649151224958333629) (1657812247354505599102232821760000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (2072265309193131998877791027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (66312489894180223964089312870400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (8289061236772527995511164108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-862366012744845307774619723284360393754833 : Int) * 66312489894180223964089312870400000000000 + (-5779738252764006591062277355586000764203 : Int) * 2072265309193131998877791027200000000000000) * (8289061236772527995511164108800000000000000 : Int) = (-4171931332574882054981263562585691670544707 : Int) * 2072265309193131998877791027200000000000000 * 66312489894180223964089312870400000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi))))) = N3.frac (-4171931332574882054981263562585691670544707) (8289061236772527995511164108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
  have hBridge1288 : (13375071534 : Rat) = N3.frac (13375071534) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13375071534 : Int)
  have hBridge1289 : ((frequencyMassUnits.getD 2 0 : Nat) : Rat) = (13375071534 : Rat) := by rfl
  have hBridge1290 : ((frequencyMassUnits.getD 2 0 : Nat) : Rat) = N3.frac (13375071534) (1) := hBridge1289.trans hBridge1288
  have hInt1291 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1292 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1293 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1294 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1295 : (13375071534 : Int) * 1 * (500000000000 : Int) = (2229178589 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1296 : (((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (2229178589) (500000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1290 hBridge771).trans (N3.div hInt1291 hInt1294 hInt1292 hInt1293 hInt1295)
  have hInt1297 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1298 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1299 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1300 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1301 : (2229178589 : Int) * 1 * (500000000000 : Int) = (2229178589 : Int) * 500000000000 * (1 : Int) := by decide +kernel
  have hBridge1302 : ((((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (2229178589) (500000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1296 hBridge2).trans (N3.div hInt1297 hInt1300 hInt1298 hInt1299 hInt1301)
  have hBridge1303 : (q11RhoFQ 2) = ((((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1304 : (q11RhoFQ 2) = N3.frac (2229178589) (500000000000) := hBridge1303.trans hBridge1302
  have hInt1305 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-35927571234798958201563879801447 : Int) * 16578122473545055991022328217600 - (-30756016458984387753266376597273 : Int) * 16578122473545055991022328217600) * (8289061236772527995511164108800 : Int) = (-2585777387907285224148751602087 : Int) * 16578122473545055991022328217600 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo))) = N3.frac (-2585777387907285224148751602087) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-17963785617334809837744579579309 : Int) * 8289061236772527995511164108800 - (-15378008229509387924384511120051 : Int) * 8289061236772527995511164108800) * (4144530618386263997755582054400 : Int) = (-1292888693912710956680034229629 : Int) * 8289061236772527995511164108800 * 8289061236772527995511164108800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi))) = N3.frac (-1292888693912710956680034229629) (4144530618386263997755582054400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-2585777387907285224148751602087 : Int) * (4144530618386263997755582054400000000000000 : Int) = (-5764159589043267738788462822451788115243 : Int) * 500000000000 * 8289061236772527995511164108800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo)))) = N3.frac (-5764159589043267738788462822451788115243) (4144530618386263997755582054400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (2072265309193131998877791027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-1292888693912710956680034229629 : Int) * (2072265309193131998877791027200000000000000 : Int) = (-2882079794430389899576838828476076213481 : Int) * 500000000000 * 4144530618386263997755582054400 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi)))) = N3.frac (-2882079794430389899576838828476076213481) (2072265309193131998877791027200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (1657812247354505599102232821760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (8289061236772527995511164108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-834386266520878096137913649151224958333629 : Int) * 4144530618386263997755582054400000000000000 + (-5764159589043267738788462822451788115243 : Int) * 1657812247354505599102232821760000000000000) * (8289061236772527995511164108800000000000000 : Int) = (-4183459651782477016167145171401028367898631 : Int) * 1657812247354505599102232821760000000000000 * 4144530618386263997755582054400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo))))) = N3.frac (-4183459651782477016167145171401028367898631) (8289061236772527995511164108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (8289061236772527995511164108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (2072265309193131998877791027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (8289061236772527995511164108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-4171931332574882054981263562585691670544707 : Int) * 2072265309193131998877791027200000000000000 + (-2882079794430389899576838828476076213481 : Int) * 8289061236772527995511164108800000000000000) * (8289061236772527995511164108800000000000000 : Int) = (-4183459651752603614579570917899595975398631 : Int) * 8289061236772527995511164108800000000000000 * 2072265309193131998877791027200000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi))))) = N3.frac (-4183459651752603614579570917899595975398631) (8289061236772527995511164108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
  have hBridge1339 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge1340 : ((frequencyMassUnits.getD 3 0 : Nat) : Rat) = (0 : Rat) := by rfl
  have hBridge1341 : ((frequencyMassUnits.getD 3 0 : Nat) : Rat) = N3.frac (0) (1) := hBridge1340.trans hBridge1339
  have hInt1342 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1343 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1344 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1345 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1346 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1347 : (((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1341 hBridge771).trans (N3.div hInt1342 hInt1345 hInt1343 hInt1344 hInt1346)
  have hInt1348 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1349 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1350 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1351 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1352 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge1353 : ((((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1347 hBridge2).trans (N3.div hInt1348 hInt1351 hInt1349 hInt1350 hInt1352)
  have hBridge1354 : (q11RhoFQ 3) = ((((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1355 : (q11RhoFQ 3) = N3.frac (0) (1) := hBridge1354.trans hBridge1353
  have hInt1356 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-20061706097661391734703990246047 : Int) * 8289061236772527995511164108800 - (-17963785617334809837744579579309 : Int) * 8289061236772527995511164108800) * (4144530618386263997755582054400 : Int) = (-1048960240163290948479705333369 : Int) * 8289061236772527995511164108800 * 8289061236772527995511164108800 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo))) = N3.frac (-1048960240163290948479705333369) (4144530618386263997755582054400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (3315624494709011198204465643520 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-8024682439059578083392508469853 : Int) * 16578122473545055991022328217600 - (-35927571234798958201563879801447 : Int) * 3315624494709011198204465643520) * (8289061236772527995511164108800 : Int) = (-2097920480249466107699331273909 : Int) * 3315624494709011198204465643520 * 16578122473545055991022328217600 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi))) = N3.frac (-2097920480249466107699331273909) (8289061236772527995511164108800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-1048960240163290948479705333369 : Int) * (1 : Int) = (0 : Int) * 1 * 4144530618386263997755582054400 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (8289061236772527995511164108800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-2097920480249466107699331273909 : Int) * (1 : Int) = (0 : Int) * 1 * 8289061236772527995511164108800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (8289061236772527995511164108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (8289061236772527995511164108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-4183459651782477016167145171401028367898631 : Int) * 1 + (0 : Int) * 8289061236772527995511164108800000000000000) * (8289061236772527995511164108800000000000000 : Int) = (-4183459651782477016167145171401028367898631 : Int) * 8289061236772527995511164108800000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo))))) = N3.frac (-4183459651782477016167145171401028367898631) (8289061236772527995511164108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (8289061236772527995511164108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (8289061236772527995511164108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-4183459651752603614579570917899595975398631 : Int) * 1 + (0 : Int) * 8289061236772527995511164108800000000000000) * (8289061236772527995511164108800000000000000 : Int) = (-4183459651752603614579570917899595975398631 : Int) * 8289061236772527995511164108800000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi))))) = N3.frac (-4183459651752603614579570917899595975398631) (8289061236772527995511164108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-14607824725766343107492347794321 : Int) * 33156244947090111982044656435200 - (-4952651216576924150128716127059 : Int) * 33156244947090111982044656435200) * (16578122473545055991022328217600 : Int) = (-4827586754594709478681815833631 : Int) * 33156244947090111982044656435200 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))) = N3.frac (-4827586754594709478681815833631) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-14607824725716557002601471508663 : Int) * 33156244947090111982044656435200 - (-4952651235180024388803047412717 : Int) * 33156244947090111982044656435200) * (16578122473545055991022328217600 : Int) = (-4827586745268266306899212047973 : Int) * 33156244947090111982044656435200 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))) = N3.frac (-4827586745268266306899212047973) (16578122473545055991022328217600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (1326249797883604479281786257408 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-2486941257893544785816973907461 : Int) * 33156244947090111982044656435200 - (-13822953844711855503341019439713 : Int) * 4144530618386263997755582054400) * (1326249797883604479281786257408 : Int) = (-242903048737460111327790872799 : Int) * 4144530618386263997755582054400 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.lo))) = N3.frac (-242903048737460111327790872799) (1326249797883604479281786257408) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (3315624494709011198204465643520 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-1989553006311756226775932997403 : Int) * 33156244947090111982044656435200 - (-13822953844761641608231895725371 : Int) * 3315624494709011198204465643520) * (33156244947090111982044656435200 : Int) = (-6072576218355920659527434248659 : Int) * 3315624494709011198204465643520 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.hi))) = N3.frac (-6072576218355920659527434248659) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (1326249797883604479281786257408 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-4827586754594709478681815833631 : Int) * 1326249797883604479281786257408 + (-242903048737460111327790872799 : Int) * 16578122473545055991022328217600) * (33156244947090111982044656435200 : Int) = (-15727749727625921740558403487237 : Int) * 16578122473545055991022328217600 * 1326249797883604479281786257408 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.lo)))) = N3.frac (-15727749727625921740558403487237) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (16578122473545055991022328217600 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-4827586745268266306899212047973 : Int) * 33156244947090111982044656435200 + (-6072576218355920659527434248659 : Int) * 16578122473545055991022328217600) * (6631248989418022396408931287040 : Int) = (-3145549941778490654665171668921 : Int) * 16578122473545055991022328217600 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.hi)))) = N3.frac (-3145549941778490654665171668921) (6631248989418022396408931287040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (197626620215714645278720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-189900861144150000 : Int) * (157148464642155793327314923 : Int) * (197626620215714645278720000000000000000 : Int) = (-596852575260527864543238326079622983009 : Int) * 150777145550319401 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G011082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-596852575260527864543238326079622983009) (197626620215714645278720000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (1581012961725717162229760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-189900861144150000 : Int) * (1257187716482548928405104471 : Int) * (1581012961725717162229760000000000000000 : Int) = (-4774820599597670846194322477348906809893 : Int) * 150777145550319401 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G011082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-4774820599597670846194322477348906809893) (1581012961725717162229760000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (3315624494709011198204465643520 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-30485809492471411181916502404249 : Int) * 3315624494709011198204465643520 - (-1989553006311756226775932997403 : Int) * 33156244947090111982044656435200) * (33156244947090111982044656435200 : Int) = (-10590279429353848914157172430219 : Int) * 33156244947090111982044656435200 * 3315624494709011198204465643520 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo))) = N3.frac (-10590279429353848914157172430219) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (4144530618386263997755582054400 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-30485809492402634990911211118591 : Int) * 4144530618386263997755582054400 - (-2486941257893544785816973907461 : Int) * 33156244947090111982044656435200) * (33156244947090111982044656435200 : Int) = (-10590279429254276704375419858903 : Int) * 33156244947090111982044656435200 * 4144530618386263997755582054400 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi))) = N3.frac (-10590279429254276704375419858903) (33156244947090111982044656435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (197626620215714645278720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (202369659100891796765409280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-596852575260527864543238326079622983009 : Int) * 33156244947090111982044656435200 + (-10590279429353848914157172430219 : Int) * 197626620215714645278720000000000000000) * (202369659100891796765409280000000000000000 : Int) = (-675814973036957833793723631539194823273091 : Int) * 197626620215714645278720000000000000000 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)))) = N3.frac (-675814973036957833793723631539194823273091) (202369659100891796765409280000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (1581012961725717162229760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (202369659100891796765409280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-4774820599597670846194322477348906809893 : Int) * 33156244947090111982044656435200 + (-10590279429254276704375419858903 : Int) * 1581012961725717162229760000000000000000) * (202369659100891796765409280000000000000000 : Int) = (-675814972718071428276102158075409827525679 : Int) * 1581012961725717162229760000000000000000 * 33156244947090111982044656435200 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)))) = N3.frac (-675814972718071428276102158075409827525679) (202369659100891796765409280000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (202369659100891796765409280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (202369659100891796765409280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-675814973036957833793723631539194823273091 : Int) * 1 + (0 : Int) * 202369659100891796765409280000000000000000) * (202369659100891796765409280000000000000000 : Int) = (-675814973036957833793723631539194823273091 : Int) * 202369659100891796765409280000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)))) + (0 : Rat)) = N3.frac (-675814973036957833793723631539194823273091) (202369659100891796765409280000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (202369659100891796765409280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (202369659100891796765409280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-675814972718071428276102158075409827525679 : Int) * 1 + (0 : Int) * 202369659100891796765409280000000000000000) * (202369659100891796765409280000000000000000 : Int) = (-675814972718071428276102158075409827525679 : Int) * 202369659100891796765409280000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)))) + (0 : Rat)) = N3.frac (-675814972718071428276102158075409827525679) (202369659100891796765409280000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (33156244947090111982044656435200 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (202369659100891796765409280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (101184829550445898382704640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-15727749727625921740558403487237 : Int) * 202369659100891796765409280000000000000000 - (-675814972718071428276102158075409827525679 : Int) * 33156244947090111982044656435200) * (101184829550445898382704640000000000000000 : Int) = (289910203254708560388788373083002154973777 : Int) * 33156244947090111982044656435200 * 202369659100891796765409280000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.lo)))) - (((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)))) + (0 : Rat))) = N3.frac (289910203254708560388788373083002154973777) (101184829550445898382704640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (6631248989418022396408931287040 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (202369659100891796765409280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (101184829550445898382704640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-3145549941778490654665171668921 : Int) * 202369659100891796765409280000000000000000 - (-675814973036957833793723631539194823273091 : Int) * 6631248989418022396408931287040) * (101184829550445898382704640000000000000000 : Int) = (289910203471321771897698429708180785659983 : Int) * 6631248989418022396408931287040 * 202369659100891796765409280000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.hi)))) - (((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)))) + (0 : Rat))) = N3.frac (289910203471321771897698429708180785659983) (101184829550445898382704640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (828906123677252799551116410880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (414453061838626399775558205440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-60259247593803493170095141442573868940623 : Int) * (414453061838626399775558205440000000000000 : Int) = (-60259247593803493170095141442573868940623 : Int) * 1 * 828906123677252799551116410880000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo)))))) = N3.frac (-60259247593803493170095141442573868940623) (414453061838626399775558205440000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (4144530618386263997755582054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (2072265309193131998877791027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-301296230599511103660679094413836729208459 : Int) * (2072265309193131998877791027200000000000000 : Int) = (-301296230599511103660679094413836729208459 : Int) * 1 * 4144530618386263997755582054400000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi)))))) = N3.frac (-301296230599511103660679094413836729208459) (2072265309193131998877791027200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (101184829550445898382704640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (2072265309193131998877791027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (51806632729828299971944775680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((289910203254708560388788373083002154973777 : Int) * 2072265309193131998877791027200000000000000 - (-301296230599511103660679094413836729208459 : Int) * 101184829550445898382704640000000000000000) * (51806632729828299971944775680000000000000000 : Int) = (155966429831398560510576624378843021576785299 : Int) * 101184829550445898382704640000000000000000 * 2072265309193131998877791027200000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.lo)))) - (((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))))))) = N3.frac (155966429831398560510576624378843021576785299) (51806632729828299971944775680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (101184829550445898382704640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (414453061838626399775558205440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (51806632729828299971944775680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((289910203471321771897698429708180785659983 : Int) * 414453061838626399775558205440000000000000 - (-60259247593803493170095141442573868940623 : Int) * 101184829550445898382704640000000000000000) * (51806632729828299971944775680000000000000000 : Int) = (155966430126542183857883488690910295875489171 : Int) * 101184829550445898382704640000000000000000 * 414453061838626399775558205440000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.hi)))) - (((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))))))) = N3.frac (155966430126542183857883488690910295875489171) (51806632729828299971944775680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (51806632729828299971944775680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (8289061236772527995511164108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (207226530919313199887779102720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((155966429831398560510576624378843021576785299 : Int) * 8289061236772527995511164108800000000000000 - (-4183459651752603614579570917899595975398631 : Int) * 51806632729828299971944775680000000000000000) * (207226530919313199887779102720000000000000000 : Int) = (728452210619409332406795770462861985692106971 : Int) * 51806632729828299971944775680000000000000000 * 8289061236772527995511164108800000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.lo)))) - (((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi)))))) = N3.frac (728452210619409332406795770462861985692106971) (207226530919313199887779102720000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (51806632729828299971944775680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (8289061236772527995511164108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (207226530919313199887779102720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((155966430126542183857883488690910295875489171 : Int) * 8289061236772527995511164108800000000000000 - (-4183459651782477016167145171401028367898631 : Int) * 51806632729828299971944775680000000000000000) * (207226530919313199887779102720000000000000000 : Int) = (728452211800730660835712584048666892699422459 : Int) * 51806632729828299971944775680000000000000000 * 8289061236772527995511164108800000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.hi)))) - (((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo)))))) = N3.frac (728452211800730660835712584048666892699422459) (207226530919313199887779102720000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (249564211977 : Int) * (549755813888 : Int) = (249564211977 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G011082FS48.d.lo) = N3.frac (249564211977) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (7798881651 : Int) * (17179869184 : Int) = (7798881651 : Int) * 1 * 34359738368 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G011082FS48.d.hi) = N3.frac (7798881651) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (207226530919313199887779102720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (207226530919313199887779102720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((728452210619409332406795770462861985692106971 : Int) * 17179869184 - (7798881651 : Int) * 207226530919313199887779102720000000000000000) * (207226530919313199887779102720000000000000000 : Int) = (634380761513605950514938886382861985692106971 : Int) * 207226530919313199887779102720000000000000000 * 17179869184 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.lo)))) - (((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G011082FS48.d.hi)) = N3.frac (634380761513605950514938886382861985692106971) (207226530919313199887779102720000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (207226530919313199887779102720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (207226530919313199887779102720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((728452211800730660835712584048666892699422459 : Int) * 549755813888 - (249564211977 : Int) * 207226530919313199887779102720000000000000000) * (207226530919313199887779102720000000000000000 : Int) = (634380763017213427557663419606166892699422459 : Int) * 207226530919313199887779102720000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.hi)))) - (((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G011082FS48.d.lo)) = N3.frac (634380763017213427557663419606166892699422459) (207226530919313199887779102720000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G011082D.lo = N3.frac (634380761513605950514938886382861985692106971) (207226530919313199887779102720000000000000000) := by simp only [q11EdgeS005G011082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G011082D.hi = N3.frac (634380763017213427557663419606166892699422459) (207226530919313199887779102720000000000000000) := by simp only [q11EdgeS005G011082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (207226530919313199887779102720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (207226530919313199887779102720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (634380761513605950514938886382861985692106971 : Int) * 207226530919313199887779102720000000000000000 = (634380761513605950514938886382861985692106971 : Int) * 207226530919313199887779102720000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.lo)))) - (((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G011082FS48.d.hi)) = q11EdgeS005G011082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (207226530919313199887779102720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (207226530919313199887779102720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (634380763017213427557663419606166892699422459 : Int) * 207226530919313199887779102720000000000000000 = (634380763017213427557663419606166892699422459 : Int) * 207226530919313199887779102720000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E2.l.hi) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E2.a.hi)))) - (((q11EdgeS005G011082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * q11EdgeS005G011082E0.l.lo) + (q11EdgeS005G011082Yp * q11EdgeS005G011082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 0 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 5 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 6 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 7 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082PE.getD 8 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 0 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 1 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 2 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 4 dflt).l.hi) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G011082Xp * (q11EdgeS005G011082FE.getD 3 dflt).l.lo) + (q11EdgeS005G011082Yp * (q11EdgeS005G011082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G011082FS48.d.lo)) = q11EdgeS005G011082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G011082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G011082C q11LiteralS005G011082S = q11EdgeS005G011082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G011082C q11LiteralS005G011082S q11EdgeS005G011082X q11EdgeS005G011082Y q11EdgeS005G011082PE q11EdgeS005G011082FE q11EdgeS005G011082E0 q11EdgeS005G011082E2 q11LiteralS005G011082FS48 q11EdgeS005G011082W
    q11EdgeS005G011082X_exact q11EdgeS005G011082Y_exact q11EdgeS005G011082PE_exact q11EdgeS005G011082FE_exact q11EdgeS005G011082E0_exact q11EdgeS005G011082E2_exact q11LiteralS005G011082FS48_exact q11EdgeS005G011082WCore_exact
theorem q11EdgeS005G011082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G011082C q11LiteralS005G011082S = (q11EdgeS005G011082W, q11EdgeS005G011082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G011082C q11LiteralS005G011082S q11EdgeS005G011082X q11EdgeS005G011082Y q11EdgeS005G011082Xp q11EdgeS005G011082Yp q11EdgeS005G011082PE q11EdgeS005G011082FE q11EdgeS005G011082E0 q11EdgeS005G011082E2 q11LiteralS005G011082FS48 q11EdgeS005G011082W q11EdgeS005G011082D
    q11EdgeS005G011082X_exact q11EdgeS005G011082Y_exact q11EdgeS005G011082Xp_exact q11EdgeS005G011082Yp_exact q11EdgeS005G011082PE_exact q11EdgeS005G011082FE_exact q11EdgeS005G011082E0_exact q11EdgeS005G011082E2_exact q11LiteralS005G011082FS48_exact q11EdgeS005G011082WCore_exact q11EdgeS005G011082DCore_exact
def q11EdgeS005G011082TAtanMagnitude : Rat := ((297114701 : Rat) / 250000000)
def q11EdgeS005G011082TAtanReduced : Rat := ((250000000 : Rat) / 297114701)
def q11EdgeS005G011082TAtanRatio : Rat := ((108655897 : Rat) / 1938458804)
def q11EdgeS005G011082TAtanDown : Rat := ((15407655547 : Rat) / 274877906944)
def q11EdgeS005G011082TAtanUp : Rat := ((61630622189 : Rat) / 1099511627776)
def q11EdgeS005G011082TAtanIndex : Nat := 3
theorem q11EdgeS005G011082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G011082T = q11EdgeS005G011082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G011082T = N3.frac (297114701) (250000000) := by simp only [q11LiteralS005G011082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 250000000 ≤ (297114701 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G011082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082TAtanMagnitude = N3.frac (297114701) (250000000) := by simp only [q11EdgeS005G011082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (297114701 : Int) * 250000000 = (297114701 : Int) * 250000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G011082T = q11EdgeS005G011082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G011082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082TAtanMagnitude = q11EdgeS005G011082TAtanReduced := by
  have hBridge1 : q11EdgeS005G011082TAtanMagnitude = N3.frac (297114701) (250000000) := by simp only [q11EdgeS005G011082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G011082TAtanReduced = N3.frac (250000000) (297114701) := by simp only [q11EdgeS005G011082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (250000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 250000000 < (297114701 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G011082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (297114701 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (297114701 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 250000000 * (297114701 : Int) = (250000000 : Int) * 1 * (297114701 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G011082TAtanMagnitude) = N3.frac (250000000) (297114701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G011082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G011082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G011082TAtanMagnitude) = N3.frac (250000000) (297114701) := hBridge14.trans hBridge13
  have hInt16 : (297114701 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (297114701 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (250000000 : Int) * 297114701 = (250000000 : Int) * 297114701 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G011082TAtanMagnitude) = q11EdgeS005G011082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G011082TAtanIndex_exact : atIdx q11EdgeS005G011082TAtanReduced = q11EdgeS005G011082TAtanIndex := by
  have hBridge1 : q11EdgeS005G011082TAtanReduced = N3.frac (250000000) (297114701) := by simp only [q11EdgeS005G011082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hBridge10 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge17 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge19 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge25 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge19).trans (N3.div hInt20 hInt23 hInt21 hInt22 hInt24)
  have hInt26 : 0 < (8 : Int) := by decide +kernel
  have hInt27 : 0 < (297114701 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 297114701 ≤ (250000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (297114701 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 297114701 ≤ (250000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (297114701 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 297114701 ≤ (250000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G011082TAtanIndex]
theorem q11EdgeS005G011082TAtanRatio_exact : (q11EdgeS005G011082TAtanReduced - (q11EdgeS005G011082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082TAtanReduced * ((q11EdgeS005G011082TAtanIndex : Rat) / 4)) = q11EdgeS005G011082TAtanRatio := by
  have hBridge1 : q11EdgeS005G011082TAtanReduced = N3.frac (250000000) (297114701) := by simp only [q11EdgeS005G011082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G011082TAtanRatio = N3.frac (108655897) (1938458804) := by simp only [q11EdgeS005G011082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G011082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G011082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G011082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G011082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (297114701 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1188458804 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((250000000 : Int) * 4 - (3 : Int) * 297114701) * (1188458804 : Int) = (108655897 : Int) * 297114701 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G011082TAtanReduced - ((q11EdgeS005G011082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (108655897) (1188458804) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (297114701 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (297114701 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (250000000 : Int) * (3 : Int) * (297114701 : Int) = (187500000 : Int) * 297114701 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G011082TAtanReduced * ((q11EdgeS005G011082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (187500000) (297114701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (297114701 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (297114701 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 297114701 + (187500000 : Int) * 1) * (297114701 : Int) = (484614701 : Int) * 1 * 297114701 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G011082TAtanReduced * ((q11EdgeS005G011082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (484614701) (297114701) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1188458804 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (297114701 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1938458804 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (484614701 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (108655897 : Int) * 297114701 * (1938458804 : Int) = (108655897 : Int) * 1188458804 * (484614701 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G011082TAtanReduced - ((q11EdgeS005G011082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082TAtanReduced * ((q11EdgeS005G011082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (108655897) (1938458804) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (1938458804 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1938458804 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (108655897 : Int) * 1938458804 = (108655897 : Int) * 1938458804 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082TAtanReduced - ((q11EdgeS005G011082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082TAtanReduced * ((q11EdgeS005G011082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082TAtanDown_exact : rdn q11EdgeS005G011082TAtanRatio = q11EdgeS005G011082TAtanDown := by
  have hBridge1 : q11EdgeS005G011082TAtanRatio = N3.frac (108655897) (1938458804) := by simp only [q11EdgeS005G011082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (1938458804 : Nat) := by decide +kernel
  have hInt3 : (61630622188 : Int) * 1938458804 ≤ (108655897 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (108655897 : Int) * 1099511627776 < ((61630622188 : Int)+1) * 1938458804 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G011082TAtanRatio * (1099511627776 : Rat)⌋ = (61630622188 : Int) := N3.floor_mul (61630622188 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G011082TAtanRatio) = N3.frac (61630622188) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (61630622188 : Int) * 274877906944 = (15407655547 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G011082TAtanRatio) = q11EdgeS005G011082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G011082TAtanUp_exact : rup q11EdgeS005G011082TAtanRatio = q11EdgeS005G011082TAtanUp := by
  have hBridge1 : q11EdgeS005G011082TAtanRatio = N3.frac (108655897) (1938458804) := by simp only [q11EdgeS005G011082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G011082TAtanRatio) = N3.frac (-108655897) (1938458804) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (108655897) (1938458804))
  have hInt3 : 0 < (1938458804 : Nat) := by decide +kernel
  have hInt4 : (-61630622189 : Int) * 1938458804 ≤ (-108655897 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-108655897 : Int) * 1099511627776 < ((-61630622189 : Int)+1) * 1938458804 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G011082TAtanRatio) * (1099511627776 : Rat)⌋ = (-61630622189 : Int) := N3.floor_mul (-61630622189 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G011082TAtanRatio) = N3.frac (61630622189) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082TAtanUp = N3.frac (61630622189) (1099511627776) := by simp only [q11EdgeS005G011082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (61630622189 : Int) * 1099511627776 = (61630622189 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G011082TAtanRatio) = q11EdgeS005G011082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G011082TAtanH0 : Rat := ((8524077145819522585338853370669291245236609759640025777827118525119891033365703043507972997110164519715719004105504413 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G011082TAtanH1 : Rat := ((37573618526332478354059653522055280247348669566400170622619137973326972112631724595107025674203 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G011082TAtanH2 : Rat := ((298262654934269938292816903192338368080597637150710515846508363380911853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G011082TAtanH3 : Rat := ((563812478299637607418547391784944876417304337359 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G011082TAtanH4 : Rat := ((828999938339962558787615 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G011082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082TAtanP1 : Rat := ((237395849454999869209 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G011082TAtanP2 : Rat := ((56356789338460961698543907862207106285681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G011082TAtanP3 : Rat := ((13378867877560420133821216276916267573570457692224216789496329 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G011082TAtanP4 : Rat := ((3176087704539667120919663839154900125925132436983154678210821920861612579985633761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G011082TAtanP5 : Rat := ((753990038562774920509970833461621592515930095702447892485518684012893786055193806977950501353974765049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G011082TAtanP6 : Rat := ((178994105685218060981323494143001367677493816409732355608461072258652342439789566591794693779016758536317377110581504476241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G011082TAtanH6_exact : hsum (-q11EdgeS005G011082TAtanDown ^ 2) 6 0 = q11EdgeS005G011082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G011082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G011082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G011082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G011082TAtanH5_exact : hsum (-q11EdgeS005G011082TAtanDown ^ 2) 5 1 = q11EdgeS005G011082TAtanH5 := by
  have hBridge1 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15407655547 : Int) * (15407655547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082TAtanDown ^ 2) = (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) := pow_two q11EdgeS005G011082TAtanDown
  have hBridge8 : (q11EdgeS005G011082TAtanDown ^ 2) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082TAtanDown ^ 2)) = N3.frac (-237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-237395849454999869209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH6)) = q11EdgeS005G011082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G011082TAtanDown ^ 2) 5 0 q11EdgeS005G011082TAtanH6 q11EdgeS005G011082TAtanH5
    q11EdgeS005G011082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_280f3b07a33066c9 : q11EdgeS005G011082TAtanH4 = N3.frac (828999938339962558787615) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082TAtanH4_exact : hsum (-q11EdgeS005G011082TAtanDown ^ 2) 4 2 = q11EdgeS005G011082TAtanH4 := by
  have hBridge1 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15407655547 : Int) * (15407655547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082TAtanDown ^ 2) = (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) := pow_two q11EdgeS005G011082TAtanDown
  have hBridge8 : (q11EdgeS005G011082TAtanDown ^ 2) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082TAtanDown ^ 2)) = N3.frac (-237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-237395849454999869209 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-237395849454999869209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH5) = N3.frac (-237395849454999869209) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-237395849454999869209 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828999938339962558787615 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH5)) = N3.frac (828999938339962558787615) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082TAtanH4 = N3.frac (828999938339962558787615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_280f3b07a33066c9
  have hInt23 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (828999938339962558787615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828999938339962558787615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH5)) = q11EdgeS005G011082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G011082TAtanDown ^ 2) 4 1 q11EdgeS005G011082TAtanH5 q11EdgeS005G011082TAtanH4
    q11EdgeS005G011082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_e8ff093dfb8359e5 : q11EdgeS005G011082TAtanH3 = N3.frac (563812478299637607418547391784944876417304337359) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082TAtanH3_exact : hsum (-q11EdgeS005G011082TAtanDown ^ 2) 3 3 = q11EdgeS005G011082TAtanH3 := by
  have hBridge1 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15407655547 : Int) * (15407655547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082TAtanDown ^ 2) = (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) := pow_two q11EdgeS005G011082TAtanDown
  have hBridge8 : (q11EdgeS005G011082TAtanDown ^ 2) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082TAtanDown ^ 2)) = N3.frac (-237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082TAtanH4 = N3.frac (828999938339962558787615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_280f3b07a33066c9
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-237395849454999869209 : Int) * (828999938339962558787615 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-196801144560357925790550302436456798609046535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH4) = N3.frac (-196801144560357925790550302436456798609046535) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-196801144560357925790550302436456798609046535 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563812478299637607418547391784944876417304337359 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH4)) = N3.frac (563812478299637607418547391784944876417304337359) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082TAtanH3 = N3.frac (563812478299637607418547391784944876417304337359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e8ff093dfb8359e5
  have hInt23 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (563812478299637607418547391784944876417304337359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563812478299637607418547391784944876417304337359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH4)) = q11EdgeS005G011082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G011082TAtanDown ^ 2) 3 2 q11EdgeS005G011082TAtanH4 q11EdgeS005G011082TAtanH3
    q11EdgeS005G011082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_8ce1de5a8e33125f : q11EdgeS005G011082TAtanH2 = N3.frac (298262654934269938292816903192338368080597637150710515846508363380911853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082TAtanH2_exact : hsum (-q11EdgeS005G011082TAtanDown ^ 2) 2 4 = q11EdgeS005G011082TAtanH2 := by
  have hBridge1 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15407655547 : Int) * (15407655547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082TAtanDown ^ 2) = (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) := pow_two q11EdgeS005G011082TAtanDown
  have hBridge8 : (q11EdgeS005G011082TAtanDown ^ 2) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082TAtanDown ^ 2)) = N3.frac (-237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082TAtanH3 = N3.frac (563812478299637607418547391784944876417304337359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e8ff093dfb8359e5
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-237395849454999869209 : Int) * (563812478299637607418547391784944876417304337359 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-133846742219271150090192018507059365738204041283870364793693412479031 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH3) = N3.frac (-133846742219271150090192018507059365738204041283870364793693412479031) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-133846742219271150090192018507059365738204041283870364793693412479031 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298262654934269938292816903192338368080597637150710515846508363380911853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH3)) = N3.frac (298262654934269938292816903192338368080597637150710515846508363380911853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082TAtanH2 = N3.frac (298262654934269938292816903192338368080597637150710515846508363380911853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8ce1de5a8e33125f
  have hInt23 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (298262654934269938292816903192338368080597637150710515846508363380911853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298262654934269938292816903192338368080597637150710515846508363380911853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH3)) = q11EdgeS005G011082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G011082TAtanDown ^ 2) 2 3 q11EdgeS005G011082TAtanH3 q11EdgeS005G011082TAtanH2
    q11EdgeS005G011082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_b45c4432b0b59915 : q11EdgeS005G011082TAtanH1 = N3.frac (37573618526332478354059653522055280247348669566400170622619137973326972112631724595107025674203) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082TAtanH1_exact : hsum (-q11EdgeS005G011082TAtanDown ^ 2) 1 5 = q11EdgeS005G011082TAtanH1 := by
  have hBridge1 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15407655547 : Int) * (15407655547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082TAtanDown ^ 2) = (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) := pow_two q11EdgeS005G011082TAtanDown
  have hBridge8 : (q11EdgeS005G011082TAtanDown ^ 2) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082TAtanDown ^ 2)) = N3.frac (-237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082TAtanH2 = N3.frac (298262654934269938292816903192338368080597637150710515846508363380911853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8ce1de5a8e33125f
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-237395849454999869209 : Int) * (298262654934269938292816903192338368080597637150710515846508363380911853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-70806316328824520181222799750028168882466348546331289136737530741994306994737735162157834277 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH2) = N3.frac (-70806316328824520181222799750028168882466348546331289136737530741994306994737735162157834277) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-70806316328824520181222799750028168882466348546331289136737530741994306994737735162157834277 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37573618526332478354059653522055280247348669566400170622619137973326972112631724595107025674203 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH2)) = N3.frac (37573618526332478354059653522055280247348669566400170622619137973326972112631724595107025674203) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082TAtanH1 = N3.frac (37573618526332478354059653522055280247348669566400170622619137973326972112631724595107025674203) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b45c4432b0b59915
  have hInt23 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (37573618526332478354059653522055280247348669566400170622619137973326972112631724595107025674203 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37573618526332478354059653522055280247348669566400170622619137973326972112631724595107025674203 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH2)) = q11EdgeS005G011082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G011082TAtanDown ^ 2) 1 4 q11EdgeS005G011082TAtanH2 q11EdgeS005G011082TAtanH1
    q11EdgeS005G011082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_ed89f1879bee3998 : q11EdgeS005G011082TAtanH0 = N3.frac (8524077145819522585338853370669291245236609759640025777827118525119891033365703043507972997110164519715719004105504413) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082TAtanH0_exact : hsum (-q11EdgeS005G011082TAtanDown ^ 2) 0 6 = q11EdgeS005G011082TAtanH0 := by
  have hBridge1 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15407655547 : Int) * (15407655547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082TAtanDown ^ 2) = (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) := pow_two q11EdgeS005G011082TAtanDown
  have hBridge8 : (q11EdgeS005G011082TAtanDown ^ 2) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082TAtanDown ^ 2)) = N3.frac (-237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082TAtanH1 = N3.frac (37573618526332478354059653522055280247348669566400170622619137973326972112631724595107025674203) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b45c4432b0b59915
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-237395849454999869209 : Int) * (37573618526332478354059653522055280247348669566400170622619137973326972112631724595107025674203 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-8919821087156819070326251018060119425971276120147516200433765237073087774161629526429038713350023746466370045315427 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH1) = N3.frac (-8919821087156819070326251018060119425971276120147516200433765237073087774161629526429038713350023746466370045315427) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-8919821087156819070326251018060119425971276120147516200433765237073087774161629526429038713350023746466370045315427 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8524077145819522585338853370669291245236609759640025777827118525119891033365703043507972997110164519715719004105504413 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH1)) = N3.frac (8524077145819522585338853370669291245236609759640025777827118525119891033365703043507972997110164519715719004105504413) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082TAtanH0 = N3.frac (8524077145819522585338853370669291245236609759640025777827118525119891033365703043507972997110164519715719004105504413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ed89f1879bee3998
  have hInt23 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8524077145819522585338853370669291245236609759640025777827118525119891033365703043507972997110164519715719004105504413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8524077145819522585338853370669291245236609759640025777827118525119891033365703043507972997110164519715719004105504413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G011082TAtanDown ^ 2)) * q11EdgeS005G011082TAtanH1)) = q11EdgeS005G011082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G011082TAtanDown ^ 2) 0 5 q11EdgeS005G011082TAtanH1 q11EdgeS005G011082TAtanH0
    q11EdgeS005G011082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G011082TAtanP0_exact : (q11EdgeS005G011082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G011082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_6f98a9b50bb78220 : q11EdgeS005G011082TAtanP1 = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082TAtanP1_exact : (q11EdgeS005G011082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082TAtanP1 := by
  have hBridge1 : q11EdgeS005G011082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (15407655547 : Int) * (15407655547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge7 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G011082TAtanDown ^ 2) = (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) := pow_two q11EdgeS005G011082TAtanDown
  have hBridge9 : (q11EdgeS005G011082TAtanDown ^ 2) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (237395849454999869209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G011082TAtanP0 * (q11EdgeS005G011082TAtanDown ^ 2)) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G011082TAtanP1 = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6f98a9b50bb78220
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237395849454999869209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (237395849454999869209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082TAtanP0 * (q11EdgeS005G011082TAtanDown ^ 2)) = q11EdgeS005G011082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082TAtanDown ^ 2) 0 q11EdgeS005G011082TAtanP0 q11EdgeS005G011082TAtanP1 q11EdgeS005G011082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_01f8380ae862f2ba : q11EdgeS005G011082TAtanP2 = N3.frac (56356789338460961698543907862207106285681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082TAtanP2_exact : (q11EdgeS005G011082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082TAtanP2 := by
  have hBridge1 : q11EdgeS005G011082TAtanP1 = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6f98a9b50bb78220
  have hBridge2 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (15407655547 : Int) * (15407655547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge7 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G011082TAtanDown ^ 2) = (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) := pow_two q11EdgeS005G011082TAtanDown
  have hBridge9 : (q11EdgeS005G011082TAtanDown ^ 2) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (237395849454999869209 : Int) * (237395849454999869209 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (56356789338460961698543907862207106285681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G011082TAtanP1 * (q11EdgeS005G011082TAtanDown ^ 2)) = N3.frac (56356789338460961698543907862207106285681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G011082TAtanP2 = N3.frac (56356789338460961698543907862207106285681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_01f8380ae862f2ba
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56356789338460961698543907862207106285681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (56356789338460961698543907862207106285681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082TAtanP1 * (q11EdgeS005G011082TAtanDown ^ 2)) = q11EdgeS005G011082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082TAtanDown ^ 2) 1 q11EdgeS005G011082TAtanP1 q11EdgeS005G011082TAtanP2 q11EdgeS005G011082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_723d12293b23a510 : q11EdgeS005G011082TAtanP3 = N3.frac (13378867877560420133821216276916267573570457692224216789496329) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082TAtanP3_exact : (q11EdgeS005G011082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082TAtanP3 := by
  have hBridge1 : q11EdgeS005G011082TAtanP2 = N3.frac (56356789338460961698543907862207106285681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_01f8380ae862f2ba
  have hBridge2 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (15407655547 : Int) * (15407655547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge7 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G011082TAtanDown ^ 2) = (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) := pow_two q11EdgeS005G011082TAtanDown
  have hBridge9 : (q11EdgeS005G011082TAtanDown ^ 2) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (56356789338460961698543907862207106285681 : Int) * (237395849454999869209 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (13378867877560420133821216276916267573570457692224216789496329 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G011082TAtanP2 * (q11EdgeS005G011082TAtanDown ^ 2)) = N3.frac (13378867877560420133821216276916267573570457692224216789496329) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G011082TAtanP3 = N3.frac (13378867877560420133821216276916267573570457692224216789496329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_723d12293b23a510
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13378867877560420133821216276916267573570457692224216789496329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (13378867877560420133821216276916267573570457692224216789496329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082TAtanP2 * (q11EdgeS005G011082TAtanDown ^ 2)) = q11EdgeS005G011082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082TAtanDown ^ 2) 2 q11EdgeS005G011082TAtanP2 q11EdgeS005G011082TAtanP3 q11EdgeS005G011082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff3f645e53dacbe8 : q11EdgeS005G011082TAtanP4 = N3.frac (3176087704539667120919663839154900125925132436983154678210821920861612579985633761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082TAtanP4_exact : (q11EdgeS005G011082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082TAtanP4 := by
  have hBridge1 : q11EdgeS005G011082TAtanP3 = N3.frac (13378867877560420133821216276916267573570457692224216789496329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_723d12293b23a510
  have hBridge2 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (15407655547 : Int) * (15407655547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge7 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G011082TAtanDown ^ 2) = (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) := pow_two q11EdgeS005G011082TAtanDown
  have hBridge9 : (q11EdgeS005G011082TAtanDown ^ 2) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (13378867877560420133821216276916267573570457692224216789496329 : Int) * (237395849454999869209 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (3176087704539667120919663839154900125925132436983154678210821920861612579985633761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G011082TAtanP3 * (q11EdgeS005G011082TAtanDown ^ 2)) = N3.frac (3176087704539667120919663839154900125925132436983154678210821920861612579985633761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G011082TAtanP4 = N3.frac (3176087704539667120919663839154900125925132436983154678210821920861612579985633761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ff3f645e53dacbe8
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3176087704539667120919663839154900125925132436983154678210821920861612579985633761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (3176087704539667120919663839154900125925132436983154678210821920861612579985633761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082TAtanP3 * (q11EdgeS005G011082TAtanDown ^ 2)) = q11EdgeS005G011082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082TAtanDown ^ 2) 3 q11EdgeS005G011082TAtanP3 q11EdgeS005G011082TAtanP4 q11EdgeS005G011082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_6e2c14e964e341d8 : q11EdgeS005G011082TAtanP5 = N3.frac (753990038562774920509970833461621592515930095702447892485518684012893786055193806977950501353974765049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082TAtanP5_exact : (q11EdgeS005G011082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082TAtanP5 := by
  have hBridge1 : q11EdgeS005G011082TAtanP4 = N3.frac (3176087704539667120919663839154900125925132436983154678210821920861612579985633761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ff3f645e53dacbe8
  have hBridge2 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (15407655547 : Int) * (15407655547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge7 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G011082TAtanDown ^ 2) = (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) := pow_two q11EdgeS005G011082TAtanDown
  have hBridge9 : (q11EdgeS005G011082TAtanDown ^ 2) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (3176087704539667120919663839154900125925132436983154678210821920861612579985633761 : Int) * (237395849454999869209 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (753990038562774920509970833461621592515930095702447892485518684012893786055193806977950501353974765049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G011082TAtanP4 * (q11EdgeS005G011082TAtanDown ^ 2)) = N3.frac (753990038562774920509970833461621592515930095702447892485518684012893786055193806977950501353974765049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G011082TAtanP5 = N3.frac (753990038562774920509970833461621592515930095702447892485518684012893786055193806977950501353974765049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6e2c14e964e341d8
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (753990038562774920509970833461621592515930095702447892485518684012893786055193806977950501353974765049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (753990038562774920509970833461621592515930095702447892485518684012893786055193806977950501353974765049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082TAtanP4 * (q11EdgeS005G011082TAtanDown ^ 2)) = q11EdgeS005G011082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082TAtanDown ^ 2) 4 q11EdgeS005G011082TAtanP4 q11EdgeS005G011082TAtanP5 q11EdgeS005G011082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_784c86dcd5375072 : q11EdgeS005G011082TAtanP6 = N3.frac (178994105685218060981323494143001367677493816409732355608461072258652342439789566591794693779016758536317377110581504476241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082TAtanP6_exact : (q11EdgeS005G011082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082TAtanP6 := by
  have hBridge1 : q11EdgeS005G011082TAtanP5 = N3.frac (753990038562774920509970833461621592515930095702447892485518684012893786055193806977950501353974765049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6e2c14e964e341d8
  have hBridge2 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (15407655547 : Int) * (15407655547 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (237395849454999869209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge7 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G011082TAtanDown ^ 2) = (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanDown) := pow_two q11EdgeS005G011082TAtanDown
  have hBridge9 : (q11EdgeS005G011082TAtanDown ^ 2) = N3.frac (237395849454999869209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (753990038562774920509970833461621592515930095702447892485518684012893786055193806977950501353974765049 : Int) * (237395849454999869209 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (178994105685218060981323494143001367677493816409732355608461072258652342439789566591794693779016758536317377110581504476241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G011082TAtanP5 * (q11EdgeS005G011082TAtanDown ^ 2)) = N3.frac (178994105685218060981323494143001367677493816409732355608461072258652342439789566591794693779016758536317377110581504476241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G011082TAtanP6 = N3.frac (178994105685218060981323494143001367677493816409732355608461072258652342439789566591794693779016758536317377110581504476241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_784c86dcd5375072
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178994105685218060981323494143001367677493816409732355608461072258652342439789566591794693779016758536317377110581504476241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (178994105685218060981323494143001367677493816409732355608461072258652342439789566591794693779016758536317377110581504476241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082TAtanP5 * (q11EdgeS005G011082TAtanDown ^ 2)) = q11EdgeS005G011082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082TAtanDown ^ 2) 5 q11EdgeS005G011082TAtanP5 q11EdgeS005G011082TAtanP6 q11EdgeS005G011082TAtanP5_exact hBridge19
def q11EdgeS005G011082TAtanSeries : QI := ⟨((129005122402718732257518202716138297653538773214598131547348342958074081098887532354284533220738027975384306022356954557737428200146597926739348093196093 : Rat) / (45045 * 2 ^ 494)), ((129005122404814140191120632522964384034292205408086202251584663170531994539548288573977484193119536062450390876018052061612453024257338543075064089356483 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G011082TAtanShifted : QI := ⟨((153691305312352378057465286311290892078162598755669978655163787201550008718013977936523174901955825139159046312055730234437982131043546323985074227943500232475241361581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((153691305312552211730552056767678816092049890589840850224205282427219923669404845255833242807577748768945040501948634088401093888425720671093819825358730458291740331859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G011082TAtanPositive : QI := ⟨((191440046910315052569629937489672917010293084757378953077602692249159893372121914198902959368335813878854761711926616346626821581276345741580126972170355179985267601581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((191440046910514886243815295160506027509044314460425083836038293750894992897656927809199940320638490183315124561292137355596920870786361974066415179464284943392562204499 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G011082TAtanValue : QI := ⟨((958005676891 : Rat) / 1099511627776), ((958005676893 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4794a2b9dd6418b6 : q11EdgeS005G011082TAtanSeries.lo = N3.frac (129005122402718732257518202716138297653538773214598131547348342958074081098887532354284533220738027975384306022356954557737428200146597926739348093196093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_b9b862af06f3697f : q11EdgeS005G011082TAtanSeries.hi = N3.frac (129005122404814140191120632522964384034292205408086202251584663170531994539548288573977484193119536062450390876018052061612453024257338543075064089356483) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G011082TAtanSeries_exact : atser q11EdgeS005G011082TAtanRatio = q11EdgeS005G011082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G011082TAtanRatio q11EdgeS005G011082TAtanDown q11EdgeS005G011082TAtanUp q11EdgeS005G011082TAtanH0 q11EdgeS005G011082TAtanP6 q11EdgeS005G011082TAtanSeries
    q11EdgeS005G011082TAtanDown_exact q11EdgeS005G011082TAtanUp_exact q11EdgeS005G011082TAtanH0_exact q11EdgeS005G011082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G011082TAtanSeries.lo = N3.frac (129005122402718732257518202716138297653538773214598131547348342958074081098887532354284533220738027975384306022356954557737428200146597926739348093196093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4794a2b9dd6418b6
      have hBridge3 : q11EdgeS005G011082TAtanSeries.hi = N3.frac (129005122404814140191120632522964384034292205408086202251584663170531994539548288573977484193119536062450390876018052061612453024257338543075064089356483) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b9b862af06f3697f
      have hBridge4 : q11EdgeS005G011082TAtanDown = N3.frac (15407655547) (274877906944) := by simp only [q11EdgeS005G011082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G011082TAtanUp = N3.frac (61630622189) (1099511627776) := by simp only [q11EdgeS005G011082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G011082TAtanH0 = N3.frac (8524077145819522585338853370669291245236609759640025777827118525119891033365703043507972997110164519715719004105504413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ed89f1879bee3998
      have hBridge7 : q11EdgeS005G011082TAtanP6 = N3.frac (178994105685218060981323494143001367677493816409732355608461072258652342439789566591794693779016758536317377110581504476241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_784c86dcd5375072
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 274877906944 ≤ (15407655547 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G011082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (15407655547 : Int) * (8524077145819522585338853370669291245236609759640025777827118525119891033365703043507972997110164519715719004105504413 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (131336044518842095022887965011212352357228387690591979898960992350589947920272636577860402487650641332280488776699490842192428911 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanH0) = N3.frac (131336044518842095022887965011212352357228387690591979898960992350589947920272636577860402487650641332280488776699490842192428911) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (15407655547 : Int) * (178994105685218060981323494143001367677493816409732355608461072258652342439789566591794693779016758536317377110581504476241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2757879525341154293183473197933837033924724107463612353676081800119592582736967229210791398289433951868050036390341949838959973358827 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanP6) = N3.frac (2757879525341154293183473197933837033924724107463612353676081800119592582736967229210791398289433951868050036390341949838959973358827) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (2757879525341154293183473197933837033924724107463612353676081800119592582736967229210791398289433951868050036390341949838959973358827 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2757879525341154293183473197933837033924724107463612353676081800119592582736967229210791398289433951868050036390341949838959973358827 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (2757879525341154293183473197933837033924724107463612353676081800119592582736967229210791398289433951868050036390341949838959973358827) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt33 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt35 : ((131336044518842095022887965011212352357228387690591979898960992350589947920272636577860402487650641332280488776699490842192428911 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2757879525341154293183473197933837033924724107463612353676081800119592582736967229210791398289433951868050036390341949838959973358827 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (129005122402718732257518202716138297653538773214598131547348342958074081098887532354284533220738027975384306022356954557737428200146597926739348093196093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanH0) - ((q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (129005122402718732257518202716138297653538773214598131547348342958074081098887532354284533220738027975384306022356954557737428200146597926739348093196093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt38 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt40 : ((131336044518842095022887965011212352357228387690591979898960992350589947920272636577860402487650641332280488776699490842192428911 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2757879525341154293183473197933837033924724107463612353676081800119592582736967229210791398289433951868050036390341949838959973358827 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (129005122402718751369623313330337549415008034896088776645686407680907692074134407183061131587920926406168696168134241003324180385216310310731963469867203 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanH0) + ((q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (129005122402718751369623313330337549415008034896088776645686407680907692074134407183061131587920926406168696168134241003324180385216310310731963469867203) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((61630622189 : Int) * 274877906944 - (15407655547 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
      have hBridge46 : (q11EdgeS005G011082TAtanUp - q11EdgeS005G011082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt50 : ((129005122402718751369623313330337549415008034896088776645686407680907692074134407183061131587920926406168696168134241003324180385216310310731963469867203 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (129005122404814140191120632522964384034292205408086202251584663170531994539548288573977484193119536062450390876018052061612453024257338543075064089356483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanH0) + ((q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G011082TAtanUp - q11EdgeS005G011082TAtanDown)) = N3.frac (129005122404814140191120632522964384034292205408086202251584663170531994539548288573977484193119536062450390876018052061612453024257338543075064089356483) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (129005122402718732257518202716138297653538773214598131547348342958074081098887532354284533220738027975384306022356954557737428200146597926739348093196093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (129005122402718732257518202716138297653538773214598131547348342958074081098887532354284533220738027975384306022356954557737428200146597926739348093196093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanH0) - ((q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G011082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (129005122404814140191120632522964384034292205408086202251584663170531994539548288573977484193119536062450390876018052061612453024257338543075064089356483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (129005122404814140191120632522964384034292205408086202251584663170531994539548288573977484193119536062450390876018052061612453024257338543075064089356483 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanH0) + ((q11EdgeS005G011082TAtanDown * q11EdgeS005G011082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G011082TAtanUp - q11EdgeS005G011082TAtanDown)) = q11EdgeS005G011082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_256192d8a938d327 : q11EdgeS005G011082TAtanShifted.lo = N3.frac (153691305312352378057465286311290892078162598755669978655163787201550008718013977936523174901955825139159046312055730234437982131043546323985074227943500232475241361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_39a2953c18caa7c5 : q11EdgeS005G011082TAtanShifted.hi = N3.frac (153691305312552211730552056767678816092049890589840850224205282427219923669404845255833242807577748768945040501948634088401093888425720671093819825358730458291740331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G011082TAtanShifted_exact : atanS q11EdgeS005G011082TAtanReduced = q11EdgeS005G011082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G011082TAtanReduced q11EdgeS005G011082TAtanRatio q11EdgeS005G011082TAtanIndex q11EdgeS005G011082TAtanSeries q11EdgeS005G011082TAtanShifted
    q11EdgeS005G011082TAtanIndex_exact q11EdgeS005G011082TAtanRatio_exact q11EdgeS005G011082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G011082TAtanShifted.lo = N3.frac (153691305312352378057465286311290892078162598755669978655163787201550008718013977936523174901955825139159046312055730234437982131043546323985074227943500232475241361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_256192d8a938d327
      have hBridge3 : q11EdgeS005G011082TAtanShifted.hi = N3.frac (153691305312552211730552056767678816092049890589840850224205282427219923669404845255833242807577748768945040501948634088401093888425720671093819825358730458291740331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39a2953c18caa7c5
      have hInt4 : (10 : Int)^21 = 1000000000000000000000 := by decide +kernel
      have hBridge5 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
      have hBridge6 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt4
      have hBridge7 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge6.trans hBridge5
      have hBridge8 : (643501108793284386802 : Rat) = N3.frac (643501108793284386802) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (643501108793284386802 : Int)
      have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt11 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (643501108793284386802 : Int) * 1 * (500000000000000000000 : Int) = (321750554396642193401 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge14 : ((643501108793284386802 : Rat) / ((10 : Rat)^21)) = N3.frac (321750554396642193401) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge8 hBridge7).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
      have hBridge15 : (643501108793284386803 : Rat) = N3.frac (643501108793284386803) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (643501108793284386803 : Int)
      have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt19 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt20 : (643501108793284386803 : Int) * 1 * (1000000000000000000000 : Int) = (643501108793284386803 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge21 : ((643501108793284386803 : Rat) / ((10 : Rat)^21)) = N3.frac (643501108793284386803) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge15 hBridge7).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
      have hBridge22 : q11EdgeS005G011082TAtanSeries.lo = N3.frac (129005122402718732257518202716138297653538773214598131547348342958074081098887532354284533220738027975384306022356954557737428200146597926739348093196093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4794a2b9dd6418b6
      have hBridge23 : q11EdgeS005G011082TAtanSeries.hi = N3.frac (129005122404814140191120632522964384034292205408086202251584663170531994539548288573977484193119536062450390876018052061612453024257338543075064089356483) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b9b862af06f3697f
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((321750554396642193401 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (129005122402718732257518202716138297653538773214598131547348342958074081098887532354284533220738027975384306022356954557737428200146597926739348093196093 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (153691305312352378057465286311290892078162598755669978655163787201550008718013977936523174901955825139159046312055730234437982131043546323985074227943500232475241361581 : Int) * 500000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G011082TAtanSeries.lo) = N3.frac (153691305312352378057465286311290892078162598755669978655163787201550008718013977936523174901955825139159046312055730234437982131043546323985074227943500232475241361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt32 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (129005122404814140191120632522964384034292205408086202251584663170531994539548288573977484193119536062450390876018052061612453024257338543075064089356483 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (153691305312552211730552056767678816092049890589840850224205282427219923669404845255833242807577748768945040501948634088401093888425720671093819825358730458291740331859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G011082TAtanSeries.hi) = N3.frac (153691305312552211730552056767678816092049890589840850224205282427219923669404845255833242807577748768945040501948634088401093888425720671093819825358730458291740331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (153691305312352378057465286311290892078162598755669978655163787201550008718013977936523174901955825139159046312055730234437982131043546323985074227943500232475241361581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (153691305312352378057465286311290892078162598755669978655163787201550008718013977936523174901955825139159046312055730234437982131043546323985074227943500232475241361581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G011082TAtanSeries.lo) = q11EdgeS005G011082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt39 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt40 : (153691305312552211730552056767678816092049890589840850224205282427219923669404845255833242807577748768945040501948634088401093888425720671093819825358730458291740331859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (153691305312552211730552056767678816092049890589840850224205282427219923669404845255833242807577748768945040501948634088401093888425720671093819825358730458291740331859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G011082TAtanSeries.hi) = q11EdgeS005G011082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G011082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_59747ad59b45e089 : q11EdgeS005G011082TAtanPositive.lo = N3.frac (191440046910315052569629937489672917010293084757378953077602692249159893372121914198902959368335813878854761711926616346626821581276345741580126972170355179985267601581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b555f57e19c0134 : q11EdgeS005G011082TAtanPositive.hi = N3.frac (191440046910514886243815295160506027509044314460425083836038293750894992897656927809199940320638490183315124561292137355596920870786361974066415179464284943392562204499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G011082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082TAtanPositive_exact : atanP q11EdgeS005G011082TAtanMagnitude = q11EdgeS005G011082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082TAtanMagnitude q11EdgeS005G011082TAtanReduced q11EdgeS005G011082TAtanShifted q11EdgeS005G011082TAtanPositive q11EdgeS005G011082TAtanReduced_exact q11EdgeS005G011082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G011082TAtanMagnitude = N3.frac (297114701) (250000000) := by simp only [q11EdgeS005G011082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082TAtanShifted.lo = N3.frac (153691305312352378057465286311290892078162598755669978655163787201550008718013977936523174901955825139159046312055730234437982131043546323985074227943500232475241361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_256192d8a938d327
  have hBridge3 : q11EdgeS005G011082TAtanShifted.hi = N3.frac (153691305312552211730552056767678816092049890589840850224205282427219923669404845255833242807577748768945040501948634088401093888425720671093819825358730458291740331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39a2953c18caa7c5
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 250000000 < (297114701 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G011082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge15 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge9).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hBridge16 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : 0 < (2 : Int) := by decide +kernel
  have hInt19 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge20 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge16, hBridge15] using N3.le hInt17 hInt18 hInt19
  have hInt21 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge22 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt21
  have hBridge23 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge22, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge24 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge22, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge23).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (153691305312552211730552056767678816092049890589840850224205282427219923669404845255833242807577748768945040501948634088401093888425720671093819825358730458291740331859 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (191440046910315052569629937489672917010293084757378953077602692249159893372121914198902959368335813878854761711926616346626821581276345741580126972170355179985267601581 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G011082TAtanShifted.hi) = N3.frac (191440046910315052569629937489672917010293084757378953077602692249159893372121914198902959368335813878854761711926616346626821581276345741580126972170355179985267601581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (153691305312352378057465286311290892078162598755669978655163787201550008718013977936523174901955825139159046312055730234437982131043546323985074227943500232475241361581 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (191440046910514886243815295160506027509044314460425083836038293750894992897656927809199940320638490183315124561292137355596920870786361974066415179464284943392562204499 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G011082TAtanShifted.lo) = N3.frac (191440046910514886243815295160506027509044314460425083836038293750894992897656927809199940320638490183315124561292137355596920870786361974066415179464284943392562204499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G011082TAtanPositive.lo = N3.frac (191440046910315052569629937489672917010293084757378953077602692249159893372121914198902959368335813878854761711926616346626821581276345741580126972170355179985267601581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_59747ad59b45e089
  have hBridge46 : q11EdgeS005G011082TAtanPositive.hi = N3.frac (191440046910514886243815295160506027509044314460425083836038293750894992897656927809199940320638490183315124561292137355596920870786361974066415179464284943392562204499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b555f57e19c0134
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (191440046910315052569629937489672917010293084757378953077602692249159893372121914198902959368335813878854761711926616346626821581276345741580126972170355179985267601581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (191440046910315052569629937489672917010293084757378953077602692249159893372121914198902959368335813878854761711926616346626821581276345741580126972170355179985267601581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G011082TAtanShifted.hi) = q11EdgeS005G011082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (191440046910514886243815295160506027509044314460425083836038293750894992897656927809199940320638490183315124561292137355596920870786361974066415179464284943392562204499 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (191440046910514886243815295160506027509044314460425083836038293750894992897656927809199940320638490183315124561292137355596920870786361974066415179464284943392562204499 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G011082TAtanShifted.lo) = q11EdgeS005G011082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G011082TAtanValue_exact : atanI q11LiteralS005G011082T = q11EdgeS005G011082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G011082T q11EdgeS005G011082TAtanMagnitude q11EdgeS005G011082TAtanPositive q11EdgeS005G011082TAtanValue q11EdgeS005G011082TAtanMagnitude_exact q11EdgeS005G011082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G011082T = N3.frac (297114701) (250000000) := by simp only [q11LiteralS005G011082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082TAtanPositive.lo = N3.frac (191440046910315052569629937489672917010293084757378953077602692249159893372121914198902959368335813878854761711926616346626821581276345741580126972170355179985267601581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_59747ad59b45e089
  have hBridge3 : q11EdgeS005G011082TAtanPositive.hi = N3.frac (191440046910514886243815295160506027509044314460425083836038293750894992897656927809199940320638490183315124561292137355596920870786361974066415179464284943392562204499) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b555f57e19c0134
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 250000000 ≤ (297114701 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G011082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt10 : (958005676891 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (191440046910315052569629937489672917010293084757378953077602692249159893372121914198902959368335813878854761711926616346626821581276345741580126972170355179985267601581 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 202492646068479329689260056095758734858374727274772102224835788485650203401347763314324137783819406382879342712638230242622407513957369797834811069675036313280741113856 rfl
  have hInt11 : (191440046910315052569629937489672917010293084757378953077602692249159893372121914198902959368335813878854761711926616346626821581276345741580126972170355179985267601581 : Int) * 1099511627776 < ((958005676891 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17224796820557967283527517679293103020446527938264812603993469711732405934802771620549594110704024618518163712930146832886114461782537720324315458324963686719258886143 rfl
  have hBridge12 : (rdn q11EdgeS005G011082TAtanPositive.lo) = N3.frac (958005676891) 1099511627776 := root129_rdn_cert (958005676891 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((958005676893 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (191440046910514886243815295160506027509044314460425083836038293750894992897656927809199940320638490183315124561292137355596920870786361974066415179464284943392562204499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 202494651567443476118953804839946683057485807887804837838435897962635686005145270024232644847733701158963329670109620288612914775399060681697314789444085240030480564223 rfl
  have hInt15 : (191440046910514886243815295160506027509044314460425083836038293750894992897656927809199940320638490183315124561292137355596920870786361974066415179464284943392562204499 : Int) * 1099511627776 ≤ (958005676893 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17222791321593820853833768935105154821335447325232076990393360234746923331005264910641087046789729842434176755458756786895607200340846836461811738555914759969519435776 rfl
  have hBridge16 : (rup q11EdgeS005G011082TAtanPositive.hi) = N3.frac (958005676893) 1099511627776 := root129_rup_cert (958005676893 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G011082TAtanValue.lo = N3.frac (958005676891) (1099511627776) := by simp only [q11EdgeS005G011082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G011082TAtanValue.hi = N3.frac (958005676893) (1099511627776) := by simp only [q11EdgeS005G011082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (958005676891 : Int) * 1099511627776 = (958005676891 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G011082TAtanPositive.lo) = q11EdgeS005G011082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (958005676893 : Int) * 1099511627776 = (958005676893 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G011082TAtanPositive.hi) = q11EdgeS005G011082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G011082T : QI := ⟨((958005676891 : Rat) / 549755813888), ((958005676893 : Rat) / 549755813888)⟩
theorem q11EdgeS005G011082T_exact : smul 2 (atanI q11LiteralS005G011082T) = q11EdgeS005G011082T := by
  exact q11TFromAtan082_exact q11LiteralS005G011082T q11EdgeS005G011082TAtanValue q11EdgeS005G011082T q11EdgeS005G011082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G011082TAtanValue.lo = N3.frac (958005676891) (1099511627776) := by simp only [q11EdgeS005G011082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G011082TAtanValue.hi = N3.frac (958005676893) (1099511627776) := by simp only [q11EdgeS005G011082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G011082T.lo = N3.frac (958005676891) (549755813888) := by simp only [q11EdgeS005G011082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G011082T.hi = N3.frac (958005676893) (549755813888) := by simp only [q11EdgeS005G011082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (958005676891 : Int) * (549755813888 : Int) = (958005676891 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G011082TAtanValue.lo) = N3.frac (958005676891) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (958005676891 : Int) * 549755813888 = (958005676891 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G011082TAtanValue.lo) = q11EdgeS005G011082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (958005676893 : Int) * (549755813888 : Int) = (958005676893 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G011082TAtanValue.hi) = N3.frac (958005676893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (958005676893 : Int) * 549755813888 = (958005676893 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G011082TAtanValue.hi) = q11EdgeS005G011082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
