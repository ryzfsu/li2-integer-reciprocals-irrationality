/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G039.Edges08_08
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

def q11EdgeS005G039082PE : List EV := [q11EdgeS005G039082P00, q11EdgeS005G039082P01, q11EdgeS005G039082P02, q11EdgeS005G039082P03, q11EdgeS005G039082P04, q11EdgeS005G039082P05, q11EdgeS005G039082P06, q11EdgeS005G039082P07, q11EdgeS005G039082P08]
def q11EdgeS005G039082FE : List EV := [q11EdgeS005G039082F00, q11EdgeS005G039082F01, q11EdgeS005G039082F02, q11EdgeS005G039082F03, q11EdgeS005G039082F04]
theorem q11EdgeS005G039082PE_exact : q11PEdges q11EdgeS005G039082X q11EdgeS005G039082Y = q11EdgeS005G039082PE := by
  change [edge (q11EdgeS005G039082X - pinnedEdge 0) q11EdgeS005G039082Y, edge (q11EdgeS005G039082X - pinnedEdge 1) q11EdgeS005G039082Y, edge (q11EdgeS005G039082X - pinnedEdge 2) q11EdgeS005G039082Y, edge (q11EdgeS005G039082X - pinnedEdge 3) q11EdgeS005G039082Y, edge (q11EdgeS005G039082X - pinnedEdge 4) q11EdgeS005G039082Y, edge (q11EdgeS005G039082X - pinnedEdge 5) q11EdgeS005G039082Y, edge (q11EdgeS005G039082X - pinnedEdge 6) q11EdgeS005G039082Y, edge (q11EdgeS005G039082X - pinnedEdge 7) q11EdgeS005G039082Y, edge (q11EdgeS005G039082X - pinnedEdge 8) q11EdgeS005G039082Y] = q11EdgeS005G039082PE
  rw [q11EdgeS005G039082P00_exact, q11EdgeS005G039082P01_exact, q11EdgeS005G039082P02_exact, q11EdgeS005G039082P03_exact, q11EdgeS005G039082P04_exact, q11EdgeS005G039082P05_exact, q11EdgeS005G039082P06_exact, q11EdgeS005G039082P07_exact, q11EdgeS005G039082P08_exact]
  rfl
theorem q11EdgeS005G039082FE_exact : q11FEdges q11EdgeS005G039082X q11EdgeS005G039082Y = q11EdgeS005G039082FE := by
  change [edge (q11EdgeS005G039082X + frequencyEdge 0) q11EdgeS005G039082Y, edge (q11EdgeS005G039082X + frequencyEdge 1) q11EdgeS005G039082Y, edge (q11EdgeS005G039082X + frequencyEdge 2) q11EdgeS005G039082Y, edge (q11EdgeS005G039082X + frequencyEdge 3) q11EdgeS005G039082Y, edge (q11EdgeS005G039082X + frequencyEdge 4) q11EdgeS005G039082Y] = q11EdgeS005G039082FE
  rw [q11EdgeS005G039082F00_exact, q11EdgeS005G039082F01_exact, q11EdgeS005G039082F02_exact, q11EdgeS005G039082F03_exact, q11EdgeS005G039082F04_exact]
  rfl
def q11EdgeS005G039082W : QI := ⟨((-2254530026675783137654971188420104039613665765821790601 : Rat) / 4456376485191890551778427535360000000000000000000000000), ((-6763590069867890312496893080753239925670628948570367337 : Rat) / 13369129455575671655335282606080000000000000000000000000)⟩
def q11EdgeS005G039082D : QI := ⟨((7635884895492137875389060000592700690468718910747 : Rat) / 2281664760418247962510554898104320000000000000000), ((22907654698670951640694901327229282326027051907889 : Rat) / 6844994281254743887531664694312960000000000000000)⟩
theorem q11EdgeS005G039082WCore_exact : q11WIcore q11EdgeS005G039082X q11EdgeS005G039082PE q11EdgeS005G039082FE q11EdgeS005G039082E0 q11EdgeS005G039082E2 q11LiteralS005G039082FS48 = q11EdgeS005G039082W := by
  exact q11WICore082_exact q11EdgeS005G039082X q11EdgeS005G039082PE q11EdgeS005G039082FE q11EdgeS005G039082E0 q11EdgeS005G039082E2 q11LiteralS005G039082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G039082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G039082X = (Li2Lean.P0.Q11Data.N3.frac (-4974246344408377713539599) (33202592173158307014245000)) := by unfold q11EdgeS005G039082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G039082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (397580357519) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (795160715041) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G039082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (450679469165) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (225339734583) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G039082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (121825561473) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (487302245893) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G039082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (510648838113) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1021297676227) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G039082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (32679709317) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (1045750698147) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G039082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (525534065513) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1051068131029) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G039082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1039592657433) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (519796328727) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G039082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (253288804345) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1013155217383) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G039082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (973226344447) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (973226344449) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G039082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-741751637041) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-46359477315) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G039082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-990612404073) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-495306202035) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G039082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-81912233809) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-327648933845) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G039082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (102290575963) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (818324608841) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G039082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2297523087585) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1148761543795) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G039082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (431776007393) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (431776007399) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G039082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (506248648955) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (253124324479) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G039082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-176068392891) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-176068392847) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G039082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0032 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((397580357519 : Int) * (1099511627776) - (973226344449) * (549755813888)) * (1099511627776) = (-178065629411) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (397580357519) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (973226344449) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-178065629411) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((795160715041 : Int) * (1099511627776) - (973226344447) * (1099511627776)) * (549755813888) = (-89032814703) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (795160715041) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (973226344447) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-89032814703) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-178065629411) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-89032814703) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((431776007393 : Int) * (549755813888) - (253124324479) * (1099511627776)) * (1099511627776) = (-74472641565) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (431776007393) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (253124324479) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-74472641565) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((431776007399 : Int) * (1099511627776) - (506248648955) * (1099511627776)) * (274877906944) = (-18618160389) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (431776007399) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (506248648955) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-18618160389) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082E0.g q11EdgeS005G039082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-74472641565) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-18618160389) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-178065629411 : Int) * (1099511627776) + (-74472641565) * (1099511627776)) * (4294967296) = (-986477621) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-178065629411) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (-74472641565) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-986477621) (4294967296)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-89032814703 : Int) * (274877906944) + (-18618160389) * (549755813888)) * (549755813888) = (-126269135481) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-89032814703) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (-18618160389) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-126269135481) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082E0.g q11EdgeS005G039082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-986477621) (4294967296)), (Li2Lean.P0.Q11Data.N3.frac (-126269135481) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (2175965080660102808485560320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((-4974246344408377713539599 : Int) * (157148464642155793327314923)) * (2175965080660102808485560320000000000000000000000000) = (-781695175775632653913637951710543664609136904135877) * (33202592173158307014245000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (-4974246344408377713539599) (33202592173158307014245000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-781695175775632653913637951710543664609136904135877) (2175965080660102808485560320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (33202592173158307014245000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (17407720645280822467884482560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((-4974246344408377713539599 : Int) * (1257187716482548928405104471)) * (17407720645280822467884482560000000000000000000000000) = (-6253561402948434992067421636228748244611520790447129) * (33202592173158307014245000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (-4974246344408377713539599) (33202592173158307014245000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6253561402948434992067421636228748244611520790447129) (17407720645280822467884482560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (33202592173158307014245000) := by decide +kernel
      have hN3W0077 : (-4974246344408377713539599 : Int) * 1 < (0 : Int) * (33202592173158307014245000) := by decide +kernel
      have hN3W0078 : (Li2Lean.P0.Q11Data.N3.frac (-4974246344408377713539599) (33202592173158307014245000)) < (0 : Rat) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.lt hN3W0076 hN3W0075 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G039082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-781695175775632653913637951710543664609136904135877) (2175965080660102808485560320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6253561402948434992067421636228748244611520790447129) (17407720645280822467884482560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_neg (not_le_of_gt hN3W0078)]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-741751637041 : Int) * (1099511627776) - (431776007399) * (1099511627776)) * (137438953472) = (-146690955555) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-741751637041) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (431776007399) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-146690955555) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-46359477315 : Int) * (1099511627776) - (431776007393) * (68719476736)) * (1099511627776) = (-1173527644433) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-46359477315) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (431776007393) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1173527644433) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F00.g q11EdgeS005G039082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-146690955555) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-1173527644433) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (2175965080660102808485560320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (2175965080660102808485560320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((-781695175775632653913637951710543664609136904135877 : Int) * (137438953472) + (-146690955555) * (2175965080660102808485560320000000000000000000000000)) * (2175965080660102808485560320000000000000000000000000) = (-3104140078569305252850509502690622838650884951010877) * (2175965080660102808485560320000000000000000000000000) * (137438953472) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (-781695175775632653913637951710543664609136904135877) (2175965080660102808485560320000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-146690955555) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-3104140078569305252850509502690622838650884951010877) (2175965080660102808485560320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (17407720645280822467884482560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (17407720645280822467884482560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((-6253561402948434992067421636228748244611520790447129 : Int) * (1099511627776) + (-1173527644433) * (17407720645280822467884482560000000000000000000000000)) * (17407720645280822467884482560000000000000000000000000) = (-24833120625186990175684611151317823809949655556072129) * (17407720645280822467884482560000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (-6253561402948434992067421636228748244611520790447129) (17407720645280822467884482560000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1173527644433) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-24833120625186990175684611151317823809949655556072129) (17407720645280822467884482560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G039082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F00.g q11EdgeS005G039082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3104140078569305252850509502690622838650884951010877) (2175965080660102808485560320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-24833120625186990175684611151317823809949655556072129) (17407720645280822467884482560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (2175965080660102808485560320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (2175965080660102808485560320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((-3104140078569305252850509502690622838650884951010877 : Int) * (2000000000000000000000) + (1693147180559945309417) * (2175965080660102808485560320000000000000000000000000)) * (2175965080660102808485560320000000000000000000000000) = (-1262025507911031728316401924574435155371376184290877) * (2175965080660102808485560320000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (-3104140078569305252850509502690622838650884951010877) (2175965080660102808485560320000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1262025507911031728316401924574435155371376184290877) (2175965080660102808485560320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (17407720645280822467884482560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (17407720645280822467884482560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((-24833120625186990175684611151317823809949655556072129 : Int) * (1000000000000000000000) + (846573590279972654709) * (17407720645280822467884482560000000000000000000000000)) * (17407720645280822467884482560000000000000000000000000) = (-10096204059920801979403046666065681932479643181032129) * (17407720645280822467884482560000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (-24833120625186990175684611151317823809949655556072129) (17407720645280822467884482560000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-10096204059920801979403046666065681932479643181032129) (17407720645280822467884482560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G039082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F00.g q11EdgeS005G039082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1262025507911031728316401924574435155371376184290877) (2175965080660102808485560320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-10096204059920801979403046666065681932479643181032129) (17407720645280822467884482560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0166 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((397580357519 : Int) * (274877906944) - (225339734583) * (549755813888)) * (549755813888) = (-53099111647) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (397580357519) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (225339734583) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-53099111647) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((795160715041 : Int) * (549755813888) - (450679469165) * (1099511627776)) * (1099511627776) = (-106198223289) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (795160715041) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (450679469165) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-106198223289) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-53099111647) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-106198223289) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-53099111647)) * (51539607552000000000000) = (-371693781529) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-53099111647) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-371693781529) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-106198223289)) * (34359738368000000000000) = (-247795854341) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-106198223289) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-247795854341) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-371693781529) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-247795854341) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0218 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((450679469165 : Int) * (549755813888) - (487302245893) * (549755813888)) * (68719476736) = (-4577847091) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (450679469165) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (487302245893) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-4577847091) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((225339734583 : Int) * (137438953472) - (121825561473) * (274877906944)) * (274877906944) = (-18311388363) * (274877906944) * (137438953472) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (225339734583) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (121825561473) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-18311388363) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4577847091) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-18311388363) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-4577847091)) * (1) = (0) * (1) * (68719476736) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-4577847091) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-18311388363)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-18311388363) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0270 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((121825561473 : Int) * (1099511627776) - (1021297676227) * (137438953472)) * (1099511627776) = (-46693184443) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (121825561473) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (1021297676227) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-46693184443) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((487302245893 : Int) * (549755813888) - (510648838113) * (549755813888)) * (137438953472) = (-5836648055) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (487302245893) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (510648838113) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-5836648055) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-46693184443) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-5836648055) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-46693184443)) * (16492674416640000000000) = (-201159199871370622079) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-46693184443) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-201159199871370622079) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (412316860416000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-5836648055)) * (412316860416000000000) = (-5028979996461157583) * (15000000000) * (137438953472) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5836648055) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-5028979996461157583) (412316860416000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-201159199871370622079) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5028979996461157583) (412316860416000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0325 : ((510648838113 : Int) * (1099511627776) - (1045750698147) * (549755813888)) * (1099511627776) = (-24453021921) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (510648838113) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1045750698147) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-24453021921) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((1021297676227 : Int) * (34359738368) - (32679709317) * (1099511627776)) * (1099511627776) = (-24453021917) * (1099511627776) * (34359738368) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (1021297676227) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (32679709317) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (-24453021917) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-24453021921) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-24453021917) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-24453021921)) * (137438953472000000000000) = (-1686762397650135003403) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-24453021921) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1686762397650135003403) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-24453021917)) * (412316860416000000000000) = (-5060287192122648472093) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-24453021917) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-5060287192122648472093) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1686762397650135003403) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5060287192122648472093) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((32679709317 : Int) * (1099511627776) - (1051068131029) * (34359738368)) * (1099511627776) = (-5317432885) * (34359738368) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (32679709317) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (1051068131029) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-5317432885) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((1045750698147 : Int) * (549755813888) - (525534065513) * (1099511627776)) * (1099511627776) = (-5317432879) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (1045750698147) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (525534065513) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-5317432879) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P04.g q11EdgeS005G039082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5317432885) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-5317432879) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-5317432885)) * (1649267441664000000000) = (-5548298631733155949) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5317432885) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-5548298631733155949) (1649267441664000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-5317432879)) * (8246337208320000000000) = (-27741493127363276723) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5317432879) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-27741493127363276723) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P04.g q11EdgeS005G039082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5548298631733155949) (1649267441664000000000)), (Li2Lean.P0.Q11Data.N3.frac (-27741493127363276723) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0426 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0427 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((525534065513 : Int) * (549755813888) - (519796328727) * (549755813888)) * (274877906944) = (2868868393) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (525534065513) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (519796328727) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (2868868393) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((1051068131029 : Int) * (1099511627776) - (1039592657433) * (1099511627776)) * (274877906944) = (2868868399) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (1051068131029) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1039592657433) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2868868399) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P05.g q11EdgeS005G039082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2868868393) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (2868868399) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (2868868393)) * (25769803776000000000000) = (230699195554814609683) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2868868393) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (230699195554814609683) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (2868868399)) * (25769803776000000000000) = (230699196037302818869) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2868868399) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (230699196037302818869) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P05.g q11EdgeS005G039082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (230699195554814609683) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (230699196037302818869) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0481 : ((1039592657433 : Int) * (1099511627776) - (1013155217383) * (1099511627776)) * (549755813888) = (13218720025) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (1039592657433) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1013155217383) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (13218720025) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((519796328727 : Int) * (274877906944) - (253288804345) * (549755813888)) * (549755813888) = (13218720037) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (519796328727) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (253288804345) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (13218720037) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P06.g q11EdgeS005G039082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13218720025) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (13218720037) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (13218720025)) * (2061584302080000000000) = (49570200093221251199) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (13218720025) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (49570200093221251199) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (13218720037)) * (51539607552000000000000) = (1239255003455531279963) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (13218720037) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1239255003455531279963) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P06.g q11EdgeS005G039082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (49570200093221251199) (2061584302080000000000)), (Li2Lean.P0.Q11Data.N3.frac (1239255003455531279963) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0530 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((253288804345 : Int) * (1099511627776) - (973226344449) * (274877906944)) * (1099511627776) = (39928872931) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (253288804345) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (973226344449) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (39928872931) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((1013155217383 : Int) * (1099511627776) - (973226344447) * (1099511627776)) * (137438953472) = (4991109117) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (1013155217383) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (973226344447) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4991109117) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P07.g q11EdgeS005G039082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (39928872931) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4991109117) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (39928872931)) * (103079215104000000000000) = (3743331837241321127069) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (39928872931) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3743331837241321127069) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (4991109117)) * (4294967296000000000000) = (155972159904586296961) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4991109117) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (155972159904586296961) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P07.g q11EdgeS005G039082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3743331837241321127069) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (155972159904586296961) (4294967296000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0574 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((-990612404073 : Int) * (68719476736) - (-46359477315) * (1099511627776)) * (1099511627776) = (-248860767033) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (-990612404073) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-46359477315) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-248860767033) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((-495306202035 : Int) * (1099511627776) - (-741751637041) * (549755813888)) * (1099511627776) = (-248860767029) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (-495306202035) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-741751637041) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-248860767029) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F01.g q11EdgeS005G039082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-248860767033) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-248860767029) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (-248860767033)) * (68719476736000000000000) = (-12103686898124749447701) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-248860767033) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-12103686898124749447701) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (-248860767029)) * (206158430208000000000000) = (-36311060693790611779939) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-248860767029) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-36311060693790611779939) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F01.g q11EdgeS005G039082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12103686898124749447701) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-36311060693790611779939) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0618 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0619 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((-81912233809 : Int) * (549755813888) - (-495306202035) * (274877906944)) * (549755813888) = (331481734417) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (-81912233809) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-495306202035) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (331481734417) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((-327648933845 : Int) * (1099511627776) - (-990612404073) * (1099511627776)) * (274877906944) = (165740867557) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (-327648933845) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-990612404073) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (165740867557) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F02.g q11EdgeS005G039082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (331481734417) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (165740867557) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (331481734417)) * (164926744166400000000000) = (21615217043383946235277) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (331481734417) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (21615217043383946235277) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (165740867557)) * (82463372083200000000000) = (10807608544416914969617) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (165740867557) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (10807608544416914969617) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F02.g q11EdgeS005G039082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (21615217043383946235277) (164926744166400000000000)), (Li2Lean.P0.Q11Data.N3.frac (10807608544416914969617) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((102290575963 : Int) * (1099511627776) - (-327648933845) * (137438953472)) * (1099511627776) = (1145973541549) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (102290575963) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-327648933845) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1145973541549) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((818324608841 : Int) * (274877906944) - (-81912233809) * (1099511627776)) * (1099511627776) = (1145973544077) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (818324608841) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-81912233809) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1145973544077) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F03.g q11EdgeS005G039082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1145973541549) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1145973544077) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1145973541549)) * (549755813888000000000000) = (2554579682381532694361) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1145973541549) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2554579682381532694361) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1145973544077)) * (549755813888000000000000) = (2554579688016896167353) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1145973544077) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2554579688016896167353) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F03.g q11EdgeS005G039082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2554579682381532694361) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2554579688016896167353) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((2297523087585 : Int) * (1099511627776) - (818324608841) * (1099511627776)) * (137438953472) = (184899809843) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (2297523087585) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (818324608841) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (184899809843) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((1148761543795 : Int) * (137438953472) - (102290575963) * (549755813888)) * (549755813888) = (739599239943) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (1148761543795) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (102290575963) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (739599239943) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F04.g q11EdgeS005G039082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (184899809843) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (739599239943) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (184899809843)) * (1) = (0) * (1) * (137438953472) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (184899809843) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (739599239943)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (739599239943) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F04.g q11EdgeS005G039082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (4294967296 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (17407720645280822467884482560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (17407720645280822467884482560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((-986477621 : Int) * (17407720645280822467884482560000000000000000000000000) - (-10096204059920801979403046666065681932479643181032129) * (4294967296)) * (17407720645280822467884482560000000000000000000000000) = (6097960146589451056575895700349739549667143181032129) * (4294967296) * (17407720645280822467884482560000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (-986477621) (4294967296)) - (Li2Lean.P0.Q11Data.N3.frac (-10096204059920801979403046666065681932479643181032129) (17407720645280822467884482560000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6097960146589451056575895700349739549667143181032129) (17407720645280822467884482560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (2175965080660102808485560320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (2175965080660102808485560320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((-126269135481 : Int) * (2175965080660102808485560320000000000000000000000000) - (-1262025507911031728316401924574435155371376184290877) * (549755813888)) * (2175965080660102808485560320000000000000000000000000) = (762245018772319264932453777047831814268776086634627) * (549755813888) * (2175965080660102808485560320000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (-126269135481) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-1262025507911031728316401924574435155371376184290877) (2175965080660102808485560320000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (762245018772319264932453777047831814268776086634627) (2175965080660102808485560320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082E0.g q11EdgeS005G039082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G039082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F00.g q11EdgeS005G039082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6097960146589451056575895700349739549667143181032129) (17407720645280822467884482560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (762245018772319264932453777047831814268776086634627) (2175965080660102808485560320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (51539607552000000000000) + (-371693781529) * (1)) * (51539607552000000000000) = (-371693781529) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-371693781529) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-371693781529) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (34359738368000000000000) + (-247795854341) * (1)) * (34359738368000000000000) = (-247795854341) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-247795854341) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-247795854341) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-371693781529) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-247795854341) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-371693781529 : Int) * (1) + (0) * (51539607552000000000000)) * (51539607552000000000000) = (-371693781529) * (51539607552000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-371693781529) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-371693781529) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-247795854341 : Int) * (1) + (0) * (34359738368000000000000)) * (34359738368000000000000) = (-247795854341) * (34359738368000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-247795854341) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-247795854341) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-371693781529) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-247795854341) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-371693781529 : Int) * (16492674416640000000000) + (-201159199871370622079) * (51539607552000000000000)) * (412316860416000000000000) = (-5028979999757815804207) * (51539607552000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-371693781529) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-201159199871370622079) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5028979999757815804207) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (412316860416000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-247795854341 : Int) * (412316860416000000000) + (-5028979996461157583) * (34359738368000000000000)) * (103079215104000000000000) = (-1257244999858676958773) * (34359738368000000000000) * (412316860416000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-247795854341) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-5028979996461157583) (412316860416000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1257244999858676958773) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5028979999757815804207) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1257244999858676958773) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-5028979999757815804207 : Int) * (137438953472000000000000) + (-1686762397650135003403) * (412316860416000000000000)) * (25769803776000000000000) = (-630579199544263800901) * (412316860416000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-5028979999757815804207) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1686762397650135003403) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-630579199544263800901) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-1257244999858676958773 : Int) * (412316860416000000000000) + (-5060287192122648472093) * (103079215104000000000000)) * (27487790694400000000000) = (-672617812770490420479) * (103079215104000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-1257244999858676958773) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-5060287192122648472093) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-672617812770490420479) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-630579199544263800901) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-672617812770490420479) (27487790694400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-630579199544263800901 : Int) * (1649267441664000000000) + (-5548298631733155949) * (25769803776000000000000)) * (206158430208000000000000) = (-5738170925320754900833) * (25769803776000000000000) * (1649267441664000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-630579199544263800901) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-5548298631733155949) (1649267441664000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5738170925320754900833) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-672617812770490420479 : Int) * (8246337208320000000000) + (-27741493127363276723) * (27487790694400000000000)) * (82463372083200000000000) = (-2295268369585104028667) * (27487790694400000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-672617812770490420479) (27487790694400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-27741493127363276723) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2295268369585104028667) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P04.g q11EdgeS005G039082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5738170925320754900833) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2295268369585104028667) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-5738170925320754900833 : Int) * (25769803776000000000000) + (230699195554814609683) * (206158430208000000000000)) * (206158430208000000000000) = (-3892577360882238023369) * (206158430208000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-5738170925320754900833) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (230699195554814609683) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3892577360882238023369) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-2295268369585104028667 : Int) * (25769803776000000000000) + (230699196037302818869) * (82463372083200000000000)) * (137438953472000000000000) = (-2595051570442891680477) * (82463372083200000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-2295268369585104028667) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (230699196037302818869) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2595051570442891680477) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P04.g q11EdgeS005G039082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P05.g q11EdgeS005G039082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3892577360882238023369) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2595051570442891680477) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-3892577360882238023369 : Int) * (2061584302080000000000) + (49570200093221251199) * (206158430208000000000000)) * (68719476736000000000000) = (354814216146629032177) * (206158430208000000000000) * (2061584302080000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-3892577360882238023369) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (49570200093221251199) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (354814216146629032177) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-2595051570442891680477 : Int) * (51539607552000000000000) + (1239255003455531279963) * (137438953472000000000000)) * (412316860416000000000000) = (2128885316315575198273) * (137438953472000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-2595051570442891680477) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1239255003455531279963) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2128885316315575198273) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P04.g q11EdgeS005G039082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P05.g q11EdgeS005G039082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P06.g q11EdgeS005G039082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (354814216146629032177) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2128885316315575198273) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((354814216146629032177 : Int) * (103079215104000000000000) + (3743331837241321127069) * (68719476736000000000000)) * (206158430208000000000000) = (8551106322922529350669) * (68719476736000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (354814216146629032177) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3743331837241321127069) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8551106322922529350669) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((2128885316315575198273 : Int) * (4294967296000000000000) + (155972159904586296961) * (412316860416000000000000)) * (412316860416000000000000) = (17102212667155859706529) * (412316860416000000000000) * (4294967296000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (2128885316315575198273) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (155972159904586296961) (4294967296000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17102212667155859706529) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P04.g q11EdgeS005G039082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P05.g q11EdgeS005G039082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P06.g q11EdgeS005G039082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P07.g q11EdgeS005G039082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8551106322922529350669) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17102212667155859706529) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (8551106322922529350669)) * (103079215104000000000000) = (8551106322922529350669) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (8551106322922529350669) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8551106322922529350669) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (17102212667155859706529)) * (206158430208000000000000) = (17102212667155859706529) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17102212667155859706529) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17102212667155859706529) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P04.g q11EdgeS005G039082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P05.g q11EdgeS005G039082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P06.g q11EdgeS005G039082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P07.g q11EdgeS005G039082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8551106322922529350669) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17102212667155859706529) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (17407720645280822467884482560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (1671141181946958956916910325760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((6097960146589451056575895700349739549667143181032129 : Int) * (206158430208000000000000) - (17102212667155859706529) * (17407720645280822467884482560000000000000000000000000)) * (1671141181946958956916910325760000000000000000000000000) = (446771900526152242376743429976808954794777775408381259) * (17407720645280822467884482560000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (6097960146589451056575895700349739549667143181032129) (17407720645280822467884482560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17102212667155859706529) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (446771900526152242376743429976808954794777775408381259) (1671141181946958956916910325760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (2175965080660102808485560320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (835570590973479478458455162880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((762245018772319264932453777047831814268776086634627 : Int) * (103079215104000000000000) - (8551106322922529350669) * (2175965080660102808485560320000000000000000000000000)) * (835570590973479478458455162880000000000000000000000000) = (223385950521726827320400453966034216487979571711056143) * (2175965080660102808485560320000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (762245018772319264932453777047831814268776086634627) (2175965080660102808485560320000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (8551106322922529350669) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (223385950521726827320400453966034216487979571711056143) (835570590973479478458455162880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082E0.g q11EdgeS005G039082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G039082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F00.g q11EdgeS005G039082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P04.g q11EdgeS005G039082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P05.g q11EdgeS005G039082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P06.g q11EdgeS005G039082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P07.g q11EdgeS005G039082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (446771900526152242376743429976808954794777775408381259) (1671141181946958956916910325760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (223385950521726827320400453966034216487979571711056143) (835570590973479478458455162880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (68719476736000000000000) + (-12103686898124749447701) * (1)) * (68719476736000000000000) = (-12103686898124749447701) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-12103686898124749447701) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-12103686898124749447701) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (-36311060693790611779939) * (1)) * (206158430208000000000000) = (-36311060693790611779939) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-36311060693790611779939) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-36311060693790611779939) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F01.g q11EdgeS005G039082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12103686898124749447701) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-36311060693790611779939) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((-12103686898124749447701 : Int) * (164926744166400000000000) + (21615217043383946235277) * (68719476736000000000000)) * (824633720832000000000000) = (-37168157560577262196027) * (68719476736000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (-12103686898124749447701) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (21615217043383946235277) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-37168157560577262196027) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((-36311060693790611779939 : Int) * (82463372083200000000000) + (10807608544416914969617) * (206158430208000000000000)) * (137438953472000000000000) = (-6194692888498882903931) * (206158430208000000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (-36311060693790611779939) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (10807608544416914969617) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6194692888498882903931) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F01.g q11EdgeS005G039082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F02.g q11EdgeS005G039082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-37168157560577262196027) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6194692888498882903931) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((-37168157560577262196027 : Int) * (549755813888000000000000) + (2554579682381532694361) * (824633720832000000000000)) * (1649267441664000000000000) = (-66672576074009926308971) * (824633720832000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (-37168157560577262196027) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2554579682381532694361) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-66672576074009926308971) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((-6194692888498882903931 : Int) * (549755813888000000000000) + (2554579688016896167353) * (137438953472000000000000)) * (549755813888000000000000) = (-22224191865978635448371) * (137438953472000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (-6194692888498882903931) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2554579688016896167353) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-22224191865978635448371) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F01.g q11EdgeS005G039082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F02.g q11EdgeS005G039082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F03.g q11EdgeS005G039082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-66672576074009926308971) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-22224191865978635448371) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((-66672576074009926308971 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (-66672576074009926308971) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (-66672576074009926308971) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-66672576074009926308971) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((-22224191865978635448371 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (-22224191865978635448371) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (-22224191865978635448371) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-22224191865978635448371) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F01.g q11EdgeS005G039082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F02.g q11EdgeS005G039082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F03.g q11EdgeS005G039082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F04.g q11EdgeS005G039082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-66672576074009926308971) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-22224191865978635448371) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (1671141181946958956916910325760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (13369129455575671655335282606080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((446771900526152242376743429976808954794777775408381259 : Int) * (549755813888000000000000) - (-22224191865978635448371) * (1671141181946958956916910325760000000000000000000000000)) * (13369129455575671655335282606080000000000000000000000000) = (4114629876258127181041497051513427153391702350972128197) * (1671141181946958956916910325760000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (446771900526152242376743429976808954794777775408381259) (1671141181946958956916910325760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-22224191865978635448371) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4114629876258127181041497051513427153391702350972128197) (13369129455575671655335282606080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (835570590973479478458455162880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (13369129455575671655335282606080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((223385950521726827320400453966034216487979571711056143 : Int) * (1649267441664000000000000) - (-66672576074009926308971) * (835570590973479478458455162880000000000000000000000000)) * (13369129455575671655335282606080000000000000000000000000) = (4114629884255642856374660788813590596710088160804632663) * (835570590973479478458455162880000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (223385950521726827320400453966034216487979571711056143) (835570590973479478458455162880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-66672576074009926308971) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4114629884255642856374660788813590596710088160804632663) (13369129455575671655335282606080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082E0.g q11EdgeS005G039082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G039082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F00.g q11EdgeS005G039082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P04.g q11EdgeS005G039082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P05.g q11EdgeS005G039082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P06.g q11EdgeS005G039082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P07.g q11EdgeS005G039082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F01.g q11EdgeS005G039082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F02.g q11EdgeS005G039082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F03.g q11EdgeS005G039082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F04.g q11EdgeS005G039082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4114629876258127181041497051513427153391702350972128197) (13369129455575671655335282606080000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4114629884255642856374660788813590596710088160804632663) (13369129455575671655335282606080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (549755813888) - (-176068392847) * (51539607552000000000000)) * (51539607552000000000000) = (20968425399831708314171) * (51539607552000000000000) * (549755813888) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-176068392847) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (20968425399831708314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (549755813888) - (-176068392891) * (103079215104000000000000)) * (103079215104000000000000) = (41936850807997969454039) * (103079215104000000000000) * (549755813888) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-176068392891) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (41936850807997969454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G039082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20968425399831708314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41936850807997969454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (20968425399831708314171)) * (25769803776000000000000) = (20968425399831708314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20968425399831708314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20968425399831708314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (41936850807997969454039)) * (51539607552000000000000) = (41936850807997969454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (41936850807997969454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41936850807997969454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G039082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20968425399831708314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41936850807997969454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (13369129455575671655335282606080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (4456376485191890551778427535360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((4114629876258127181041497051513427153391702350972128197 : Int) * (51539607552000000000000) - (41936850807997969454039) * (13369129455575671655335282606080000000000000000000000000)) * (4456376485191890551778427535360000000000000000000000000) = (-2254530026675783137654971188420104039613665765821790601) * (13369129455575671655335282606080000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (4114629876258127181041497051513427153391702350972128197) (13369129455575671655335282606080000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (41936850807997969454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2254530026675783137654971188420104039613665765821790601) (4456376485191890551778427535360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (13369129455575671655335282606080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (13369129455575671655335282606080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((4114629884255642856374660788813590596710088160804632663 : Int) * (25769803776000000000000) - (20968425399831708314171) * (13369129455575671655335282606080000000000000000000000000)) * (13369129455575671655335282606080000000000000000000000000) = (-6763590069867890312496893080753239925670628948570367337) * (13369129455575671655335282606080000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (4114629884255642856374660788813590596710088160804632663) (13369129455575671655335282606080000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20968425399831708314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6763590069867890312496893080753239925670628948570367337) (13369129455575671655335282606080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082E0.g q11EdgeS005G039082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G039082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F00.g q11EdgeS005G039082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P04.g q11EdgeS005G039082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P05.g q11EdgeS005G039082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P06.g q11EdgeS005G039082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P07.g q11EdgeS005G039082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F01.g q11EdgeS005G039082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F02.g q11EdgeS005G039082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F03.g q11EdgeS005G039082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F04.g q11EdgeS005G039082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G039082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2254530026675783137654971188420104039613665765821790601) (4456376485191890551778427535360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6763590069867890312496893080753239925670628948570367337) (13369129455575671655335282606080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G039082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2254530026675783137654971188420104039613665765821790601) (4456376485191890551778427535360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6763590069867890312496893080753239925670628948570367337) (13369129455575671655335282606080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G039082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082E0.g q11EdgeS005G039082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G039082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F00.g q11EdgeS005G039082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P04.g q11EdgeS005G039082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P05.g q11EdgeS005G039082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P06.g q11EdgeS005G039082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P07.g q11EdgeS005G039082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F01.g q11EdgeS005G039082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F02.g q11EdgeS005G039082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F03.g q11EdgeS005G039082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F04.g q11EdgeS005G039082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G039082FS48.v))) q11EdgeS005G039082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082E0.g q11EdgeS005G039082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G039082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F00.g q11EdgeS005G039082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P00.g q11EdgeS005G039082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P01.g q11EdgeS005G039082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P02.g q11EdgeS005G039082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P03.g q11EdgeS005G039082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P04.g q11EdgeS005G039082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P05.g q11EdgeS005G039082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P06.g q11EdgeS005G039082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082P07.g q11EdgeS005G039082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F01.g q11EdgeS005G039082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F02.g q11EdgeS005G039082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F03.g q11EdgeS005G039082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G039082F04.g q11EdgeS005G039082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G039082FS48.v))) = q11EdgeS005G039082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G039082DCore_exact : q11DIcore q11EdgeS005G039082Xp q11EdgeS005G039082Yp q11EdgeS005G039082PE q11EdgeS005G039082FE q11EdgeS005G039082E0 q11EdgeS005G039082E2 q11LiteralS005G039082FS48 = q11EdgeS005G039082D := by
  refine q11DICore082_exact q11EdgeS005G039082Xp q11EdgeS005G039082Yp q11EdgeS005G039082PE q11EdgeS005G039082FE q11EdgeS005G039082E0 q11EdgeS005G039082E2 q11LiteralS005G039082FS48 q11EdgeGlobals082L11 q11EdgeS005G039082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G039082Xp = N3.frac (-208320051913216200000) (6640518434631661402849) := by simp only [q11EdgeS005G039082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G039082Yp = N3.frac (-1520220721530650461252421) (1328103686926332280569800) := by simp only [q11EdgeS005G039082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G039082FS48.c0 = N3.frac (1118239994344227493120510806722276984394217913105350149712975202845038073578344517013671336411388609077704490966202604120723487153520558222319759836841221438048483186941774445918891214410281713970302675031287031266790131545228662463519801803363596747964960049723211368657271091366261487910329685374974375191578762241552426738077117321657834437033899721654336614153230816011867895719837152107723452456908156443579075534429878163280611820222152804582673049516092892309010463714070953113526037567021235492223617143338783272313550212576174844473908786359257134515653831827596144615832644496105875164775462630411706789284093241214324887353703879973715983411797818686396858045439717805297547316416247339611926488151256699060534424466662547678276033806249314454813380362868960141306546269468014879832868496199644774677945841807430217697710275486952623807250382943912633453930332564049355161487824668728587488880907591208180912055785664291057396696172281352028305483901358864479294876857550306691881609686906424337437203101635533770147953358521428713843201) (2922101924861188495968223101495524282940207175997175257190583600552830531786353488111026138348460006193671301839451997015516426765262507427940453238838564291966361136809512296928533591970825355528471169110102822427901498780661892711614490764609155407697329048007755928755536504996798133061670810686173262808565349962373401355299998077409688169647742544664245553615046089668764948427263435643316694143013745815392485481913165076442538215313274414966389974320141969573193870950357865326867028032934764026780105556523997574147547399818964132110501643430781022122010155716287261194051249140784263822291146516657975187815975243505906062024232755056367806172198906163053505145323685278411237965387685969505685351028279633940963899642353338265500645086976343415602489321951960253393691391616637553829484483876045012599714561433516131074495894678983758394076463280124687500712660747062841763559101333016429329432337929258813198694724572293998199636028573444615592205892860999087906653114700952697956920516497719784646187122975395646904945358521428713843201) := by simp only [q11LiteralS005G039082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G039082FS48.c1 = N3.frac (-6983501072496417117281211609088176060766030432328554083616687370930886346609356678377627175955374998020643256303627159846496125545343443663079593239787647778300298217502757622888632323065529478260591783730264664269335336702463686874002318108155026878265197301577399342869798610414338259967706671167386242463375764274573441170029973539403202113741115532817363173105983734173540085058841743725619560115830292417647951368285571445108240696197869215229072187015919529675264231197107579674550421063854311599781676743703884924606232028067857216197745209245420635975963791056207441379288981230693445317696372675725247681489989931605175254912395460859009759082829111893514948864060458362647739538577802315137745133951872593804175688021749109969442789944620495777765202694806909996475388824351563241778636673439181123263915226423038033761287983016456855939489323252473768109225145231795967388424978127083003382033975313867486390954545686963426157741488297724109632881929123868348539134333714762978603348264266672284397794342562519348278173180639171324536972941881180129880679649) (19404271699913384099751301698662390154175550050445080690479833814107480148883517673087395640613198200254923857512724737945150178572752338775049993050498640402578432408989312450698459847635893926182129117066662444408247202342656422151788825926883789122034672781874323619128867619581290201094717884184256892308068122991935724781475632898856107927561160179672323097411847284293741250358266065624421514353163463216061285302162867034439829829124667848907953845875059018812130973839114017909901653170447902496640342632220136534776318516206112267946966660512329615593177361830531069798045118903807055974912252544914316753831372158448281167510259964813457192662427301207644692575853469981646046597065394344249219666954887608403454961549778801188849178963482311668176790260286005564736836769981543354816499323156160598405788122022094914208617807674301198560885226162080911334267807994396907062084412835099818902088602445954635944116276928755407411276758253354866887992132380071756096339757442018765337383913984169138528455085410852450933242392259072008412024143881180129880679649) := by simp only [q11LiteralS005G039082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G039082FS48.s0 = N3.frac (-2699670160283749360486695753028936561829119397676532045582654253590182352914803905864821911382576368075014390610639781182640873728786646298421348659314945293633711298257664264918906216491952534053194838731232984482790566071670562920022023319165769407985636115571272845175050029532535328856102442584363611926027410805216266089467987686286046965304533051978284057075685918412595883000146293279218803486914016189669075637420018391836078271820269364772114115402957014554738062694159081737606919464884847931982397471305108988230337443839311773607523407858195909791290352016568477076195265588297265943481083906044763724980246563469708338303936951244770253010470564990881976542996850523529252123838646256927987861555175157789594758368498823904811236160522693352834759991445196902127897381844374889939810500756805837269674626267523431423244981472767780154142721500295537627114614006354401337101921049351443066909530142485483668179020721771257512696808320688819889004001467031793363222417356279814104761957178878973693476927978727568499829360474528000000000) (2922101924861188495968223101495524282940207175997175257190583600552830531786353488111026138348460006193671301839451997015516426765262507427940453238838564291966361136809512296928533591970825355528471169110102822427901498780661892711614490764609155407697329048007755928755536504996798133061670810686173262808565349962373401355299998077409688169647742544664245553615046089668764948427263435643316694143013745815392485481913165076442538215313274414966389974320141969573193870950357865326867028032934764026780105556523997574147547399818964132110501643430781022122010155716287261194051249140784263822291146516657975187815975243505906062024232755056367806172198906163053505145323685278411237965387685969505685351028279633940963899642353338265500645086976343415602489321951960253393691391616637553829484483876045012599714561433516131074495894678983758394076463280124687500712660747062841763559101333016429329432337929258813198694724572293998199636028573444615592205892860999087906653114700952697956920516497719784646187122975395646904945358521428713843201) := by simp only [q11LiteralS005G039082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G039082FS48.s1 = N3.frac (18104045762605132261432642817300020841592861686189174137038666217261092804945020512981162369814185359790028308209271168174063018838363783153884450528578021080833924062473091597662162379669544237397083991758246879679289634459054525159329937111387474225213379089366214547173054179141620123265709584461567201027460115015398383205397471281223479835952942969362100958205305009724896045901775902958691467385228087373515336568102051595381334530354449437070646012966875187074462402943693725701527077241986916339235992968232144231759156534558725656957968003970982922660830376910315223976531375726034716966866273377136159359275362069246683227860541171148196459313250033613148162541695612095065502740800738129995526223426575468802803907289564686917831514576448695146717693234456690368339012854128600252620428953099034223361115291199752916316175958849533560299653507892836613747677475290735823795202251757767362737595181820176330622583307593941787364217860714811935802194869299323859692159489818116375069245610979130051279698097114511592116824948196846004197436095244695486000000000) (19404271699913384099751301698662390154175550050445080690479833814107480148883517673087395640613198200254923857512724737945150178572752338775049993050498640402578432408989312450698459847635893926182129117066662444408247202342656422151788825926883789122034672781874323619128867619581290201094717884184256892308068122991935724781475632898856107927561160179672323097411847284293741250358266065624421514353163463216061285302162867034439829829124667848907953845875059018812130973839114017909901653170447902496640342632220136534776318516206112267946966660512329615593177361830531069798045118903807055974912252544914316753831372158448281167510259964813457192662427301207644692575853469981646046597065394344249219666954887608403454961549778801188849178963482311668176790260286005564736836769981543354816499323156160598405788122022094914208617807674301198560885226162080911334267807994396907062084412835099818902088602445954635944116276928755407411276758253354866887992132380071756096339757442018765337383913984169138528455085410852450933242392259072008412024143881180129880679649) := by simp only [q11LiteralS005G039082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G039082FS48.v.lo = N3.frac (-176068392891) (549755813888) := by simp only [q11LiteralS005G039082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G039082FS48.v.hi = N3.frac (-176068392847) (549755813888) := by simp only [q11LiteralS005G039082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G039082FS48.d.lo = N3.frac (1816291269) (549755813888) := by simp only [q11LiteralS005G039082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G039082FS48.d.hi = N3.frac (1816291731) (549755813888) := by simp only [q11LiteralS005G039082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G039082P00.g.lo = N3.frac (397580357519) (549755813888) := by simp only [q11EdgeS005G039082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G039082P00.g.hi = N3.frac (795160715041) (1099511627776) := by simp only [q11EdgeS005G039082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G039082P00.l.lo = N3.frac (-2010544213653) (2199023255552) := by simp only [q11EdgeS005G039082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G039082P00.l.hi = N3.frac (-2010544213643) (2199023255552) := by simp only [q11EdgeS005G039082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G039082P00.a.lo = N3.frac (-412490014983) (274877906944) := by simp only [q11EdgeS005G039082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G039082P00.a.hi = N3.frac (-824980029965) (549755813888) := by simp only [q11EdgeS005G039082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G039082PE.getD 0 dflt).g.lo = q11EdgeS005G039082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G039082PE.getD 0 dflt).g.lo = N3.frac (397580357519) (549755813888) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G039082PE.getD 0 dflt).g.hi = q11EdgeS005G039082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G039082PE.getD 0 dflt).g.hi = N3.frac (795160715041) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G039082PE.getD 0 dflt).l.lo = q11EdgeS005G039082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G039082PE.getD 0 dflt).l.lo = N3.frac (-2010544213653) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G039082PE.getD 0 dflt).l.hi = q11EdgeS005G039082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G039082PE.getD 0 dflt).l.hi = N3.frac (-2010544213643) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G039082PE.getD 0 dflt).a.lo = q11EdgeS005G039082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G039082PE.getD 0 dflt).a.lo = N3.frac (-412490014983) (274877906944) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G039082PE.getD 0 dflt).a.hi = q11EdgeS005G039082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G039082PE.getD 0 dflt).a.hi = N3.frac (-824980029965) (549755813888) := hBridge33.trans hBridge22
  have hInt35 : 0 < (6640518434631661402849 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-208320051913216200000 : Int) * 1 < (0 : Int) * 6640518434631661402849 := by decide +kernel
  have hBridge38 : q11EdgeS005G039082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-208320051913216200000 : Int) * (-2010544213643 : Int) * (228166476041824796251055489810432 : Int) = (6544323046248846914188259634375 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) = N3.frac (6544323046248846914188259634375) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-208320051913216200000 : Int) * (-2010544213653 : Int) * (228166476041824796251055489810432 : Int) = (6544323046281396922299699665625 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) = N3.frac (6544323046281396922299699665625) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1328103686926332280569800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-1520220721530650461252421 : Int) * 1 < (0 : Int) * 1328103686926332280569800 := by decide +kernel
  have hBridge52 : q11EdgeS005G039082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (11232811128212913046205808729128960 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-1520220721530650461252421 : Int) * (-824980029965 : Int) * (11232811128212913046205808729128960 : Int) = (19294642098488768279845589969366081 : Int) * 1328103686926332280569800 * 549755813888 := by decide +kernel
  have hBridge57 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi) = N3.frac (19294642098488768279845589969366081) (11232811128212913046205808729128960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-1520220721530650461252421 : Int) * (-412490014983 : Int) * (365066361666919674001688783696691200 : Int) = (627075868201645079455746999235023843 : Int) * 1328103686926332280569800 * 274877906944 := by decide +kernel
  have hBridge62 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo) = N3.frac (627075868201645079455746999235023843) (365066361666919674001688783696691200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (11232811128212913046205808729128960 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (146026544666767869600675513478676480 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((6544323046248846914188259634375 : Int) * 11232811128212913046205808729128960 + (19294642098488768279845589969366081 : Int) * 228166476041824796251055489810432) * (146026544666767869600675513478676480 : Int) = (255018714029953249663073155767759053 : Int) * 228166476041824796251055489810432 * 11232811128212913046205808729128960 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) = N3.frac (255018714029953249663073155767759053) (146026544666767869600675513478676480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((6544323046281396922299699665625 : Int) * 365066361666919674001688783696691200 + (627075868201645079455746999235023843 : Int) * 228166476041824796251055489810432) * (365066361666919674001688783696691200 : Int) = (637546785075695314531426518700023843 : Int) * 228166476041824796251055489810432 * 365066361666919674001688783696691200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) = N3.frac (637546785075695314531426518700023843) (365066361666919674001688783696691200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G039082P01.g.lo = N3.frac (450679469165) (549755813888) := by simp only [q11EdgeS005G039082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G039082P01.g.hi = N3.frac (225339734583) (274877906944) := by simp only [q11EdgeS005G039082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G039082P01.l.lo = N3.frac (-707291784947) (1099511627776) := by simp only [q11EdgeS005G039082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G039082P01.l.hi = N3.frac (-353645892473) (549755813888) := by simp only [q11EdgeS005G039082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G039082P01.a.lo = N3.frac (-1668294803819) (1099511627776) := by simp only [q11EdgeS005G039082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G039082P01.a.hi = N3.frac (-1668294803817) (1099511627776) := by simp only [q11EdgeS005G039082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G039082PE.getD 1 dflt).g.lo = q11EdgeS005G039082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G039082PE.getD 1 dflt).g.lo = N3.frac (450679469165) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G039082PE.getD 1 dflt).g.hi = q11EdgeS005G039082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G039082PE.getD 1 dflt).g.hi = N3.frac (225339734583) (274877906944) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G039082PE.getD 1 dflt).l.lo = q11EdgeS005G039082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G039082PE.getD 1 dflt).l.lo = N3.frac (-707291784947) (1099511627776) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G039082PE.getD 1 dflt).l.hi = q11EdgeS005G039082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G039082PE.getD 1 dflt).l.hi = N3.frac (-353645892473) (549755813888) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G039082PE.getD 1 dflt).a.lo = q11EdgeS005G039082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G039082PE.getD 1 dflt).a.lo = N3.frac (-1668294803819) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G039082PE.getD 1 dflt).a.hi = q11EdgeS005G039082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G039082PE.getD 1 dflt).a.hi = N3.frac (-1668294803817) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-208320051913216200000 : Int) * (-353645892473 : Int) * (57041619010456199062763872452608 : Int) = (1151117666857359909262525978125 : Int) * 6640518434631661402849 * 549755813888 := by decide +kernel
  have hBridge95 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) = N3.frac (1151117666857359909262525978125) (57041619010456199062763872452608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-208320051913216200000 : Int) * (-707291784947 : Int) * (114083238020912398125527744905216 : Int) = (2302235333717974819336195959375 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge100 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) = N3.frac (2302235333717974819336195959375) (114083238020912398125527744905216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1520220721530650461252421 : Int) * (-1668294803817 : Int) * (1460265446667678696006755134786764800 : Int) = (2536176330384514699207508252311290957 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi) = N3.frac (2536176330384514699207508252311290957) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1520220721530650461252421 : Int) * (-1668294803819 : Int) * (1460265446667678696006755134786764800 : Int) = (2536176330387555140650569553233795799 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo) = N3.frac (2536176330387555140650569553233795799) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (57041619010456199062763872452608 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((1151117666857359909262525978125 : Int) * 1460265446667678696006755134786764800 + (2536176330384514699207508252311290957 : Int) * 57041619010456199062763872452608) * (1460265446667678696006755134786764800 : Int) = (2565644942656063112884628917351290957 : Int) * 57041619010456199062763872452608 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) = N3.frac (2565644942656063112884628917351290957) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((2302235333717974819336195959375 : Int) * 1460265446667678696006755134786764800 + (2536176330387555140650569553233795799 : Int) * 114083238020912398125527744905216) * (1460265446667678696006755134786764800 : Int) = (2565644942659145218338072861513795799 : Int) * 114083238020912398125527744905216 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) = N3.frac (2565644942659145218338072861513795799) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G039082P02.g.lo = N3.frac (121825561473) (137438953472) := by simp only [q11EdgeS005G039082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G039082P02.g.hi = N3.frac (487302245893) (549755813888) := by simp only [q11EdgeS005G039082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G039082P02.l.lo = N3.frac (-14779273933) (34359738368) := by simp only [q11EdgeS005G039082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G039082P02.l.hi = N3.frac (-472936765855) (1099511627776) := by simp only [q11EdgeS005G039082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G039082P02.a.lo = N3.frac (-839796329569) (549755813888) := by simp only [q11EdgeS005G039082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G039082P02.a.hi = N3.frac (-26243635299) (17179869184) := by simp only [q11EdgeS005G039082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G039082PE.getD 2 dflt).g.lo = q11EdgeS005G039082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G039082PE.getD 2 dflt).g.lo = N3.frac (121825561473) (137438953472) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G039082PE.getD 2 dflt).g.hi = q11EdgeS005G039082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G039082PE.getD 2 dflt).g.hi = N3.frac (487302245893) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G039082PE.getD 2 dflt).l.lo = q11EdgeS005G039082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G039082PE.getD 2 dflt).l.lo = N3.frac (-14779273933) (34359738368) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G039082PE.getD 2 dflt).l.hi = q11EdgeS005G039082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G039082PE.getD 2 dflt).l.hi = N3.frac (-472936765855) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G039082PE.getD 2 dflt).a.lo = q11EdgeS005G039082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G039082PE.getD 2 dflt).a.lo = N3.frac (-839796329569) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G039082PE.getD 2 dflt).a.hi = q11EdgeS005G039082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G039082PE.getD 2 dflt).a.hi = N3.frac (-26243635299) (17179869184) := hBridge137.trans hBridge126
  have hInt139 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-208320051913216200000 : Int) * (-472936765855 : Int) * (114083238020912398125527744905216 : Int) = (1539409556477846480615513296875 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) = N3.frac (1539409556477846480615513296875) (114083238020912398125527744905216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (3565101188153512441422742028288 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-208320051913216200000 : Int) * (-14779273933 : Int) * (3565101188153512441422742028288 : Int) = (48106548640034421294583040625 : Int) * 6640518434631661402849 * 34359738368 := by decide +kernel
  have hBridge148 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) = N3.frac (48106548640034421294583040625) (3565101188153512441422742028288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (22816647604182479625105548981043200 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-1520220721530650461252421 : Int) * (-26243635299 : Int) * (22816647604182479625105548981043200 : Int) = (39896118189833027755354667504808879 : Int) * 1328103686926332280569800 * 17179869184 := by decide +kernel
  have hBridge153 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi) = N3.frac (39896118189833027755354667504808879) (22816647604182479625105548981043200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-1520220721530650461252421 : Int) * (-839796329569 : Int) * (730132723333839348003377567393382400 : Int) = (1276675782076177108892880010615136549 : Int) * 1328103686926332280569800 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo) = N3.frac (1276675782076177108892880010615136549) (730132723333839348003377567393382400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (22816647604182479625105548981043200 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (22816647604182479625105548981043200 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((1539409556477846480615513296875 : Int) * 22816647604182479625105548981043200 + (39896118189833027755354667504808879 : Int) * 114083238020912398125527744905216) * (22816647604182479625105548981043200 : Int) = (40204000101128597051477770164183879 : Int) * 114083238020912398125527744905216 * 22816647604182479625105548981043200 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) = N3.frac (40204000101128597051477770164183879) (22816647604182479625105548981043200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (3565101188153512441422742028288 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((48106548640034421294583040625 : Int) * 730132723333839348003377567393382400 + (1276675782076177108892880010615136549 : Int) * 3565101188153512441422742028288) * (730132723333839348003377567393382400 : Int) = (1286528003237656158374010617335136549 : Int) * 3565101188153512441422742028288 * 730132723333839348003377567393382400 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) = N3.frac (1286528003237656158374010617335136549) (730132723333839348003377567393382400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G039082P03.g.lo = N3.frac (510648838113) (549755813888) := by simp only [q11EdgeS005G039082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G039082P03.g.hi = N3.frac (1021297676227) (1099511627776) := by simp only [q11EdgeS005G039082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G039082P03.l.lo = N3.frac (-559593795659) (2199023255552) := by simp only [q11EdgeS005G039082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G039082P03.l.hi = N3.frac (-559593795657) (2199023255552) := by simp only [q11EdgeS005G039082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G039082P03.a.lo = N3.frac (-843625514183) (549755813888) := by simp only [q11EdgeS005G039082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G039082P03.a.hi = N3.frac (-421812757091) (274877906944) := by simp only [q11EdgeS005G039082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G039082PE.getD 3 dflt).g.lo = q11EdgeS005G039082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G039082PE.getD 3 dflt).g.lo = N3.frac (510648838113) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G039082PE.getD 3 dflt).g.hi = q11EdgeS005G039082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G039082PE.getD 3 dflt).g.hi = N3.frac (1021297676227) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G039082PE.getD 3 dflt).l.lo = q11EdgeS005G039082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G039082PE.getD 3 dflt).l.lo = N3.frac (-559593795659) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G039082PE.getD 3 dflt).l.hi = q11EdgeS005G039082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G039082PE.getD 3 dflt).l.hi = N3.frac (-559593795657) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G039082PE.getD 3 dflt).a.lo = q11EdgeS005G039082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G039082PE.getD 3 dflt).a.lo = N3.frac (-843625514183) (549755813888) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G039082PE.getD 3 dflt).a.hi = q11EdgeS005G039082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G039082PE.getD 3 dflt).a.hi = N3.frac (-421812757091) (274877906944) := hBridge185.trans hBridge174
  have hInt187 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (17551267387832676634696576139264 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-208320051913216200000 : Int) * (-559593795657 : Int) * (17551267387832676634696576139264 : Int) = (140113712213437425625555340625 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) = N3.frac (140113712213437425625555340625) (17551267387832676634696576139264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-208320051913216200000 : Int) * (-559593795659 : Int) * (228166476041824796251055489810432 : Int) = (1821478258781196534754507434375 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) = N3.frac (1821478258781196534754507434375) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-1520220721530650461252421 : Int) * (-421812757091 : Int) * (365066361666919674001688783696691200 : Int) = (641248493935713016723494566908667311 : Int) * 1328103686926332280569800 * 274877906944 := by decide +kernel
  have hBridge201 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi) = N3.frac (641248493935713016723494566908667311) (365066361666919674001688783696691200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-1520220721530650461252421 : Int) * (-843625514183 : Int) * (730132723333839348003377567393382400 : Int) = (1282496987872946254168519784278587043 : Int) * 1328103686926332280569800 * 549755813888 := by decide +kernel
  have hBridge206 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo) = N3.frac (1282496987872946254168519784278587043) (730132723333839348003377567393382400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (17551267387832676634696576139264 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((140113712213437425625555340625 : Int) * 365066361666919674001688783696691200 + (641248493935713016723494566908667311 : Int) * 17551267387832676634696576139264) * (365066361666919674001688783696691200 : Int) = (644162859149752515176506117993667311 : Int) * 17551267387832676634696576139264 * 365066361666919674001688783696691200 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) = N3.frac (644162859149752515176506117993667311) (365066361666919674001688783696691200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((1821478258781196534754507434375 : Int) * 730132723333839348003377567393382400 + (1282496987872946254168519784278587043 : Int) * 228166476041824796251055489810432) * (730132723333839348003377567393382400 : Int) = (1288325718301046083079734208068587043 : Int) * 228166476041824796251055489810432 * 730132723333839348003377567393382400 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) = N3.frac (1288325718301046083079734208068587043) (730132723333839348003377567393382400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G039082P04.g.lo = N3.frac (32679709317) (34359738368) := by simp only [q11EdgeS005G039082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G039082P04.g.hi = N3.frac (1045750698147) (1099511627776) := by simp only [q11EdgeS005G039082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G039082P04.l.lo = N3.frac (-115535281257) (1099511627776) := by simp only [q11EdgeS005G039082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G039082P04.l.hi = N3.frac (-231070562511) (2199023255552) := by simp only [q11EdgeS005G039082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G039082P04.a.lo = N3.frac (-1692784085251) (1099511627776) := by simp only [q11EdgeS005G039082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G039082P04.a.hi = N3.frac (-1692784085249) (1099511627776) := by simp only [q11EdgeS005G039082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G039082PE.getD 4 dflt).g.lo = q11EdgeS005G039082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G039082PE.getD 4 dflt).g.lo = N3.frac (32679709317) (34359738368) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G039082PE.getD 4 dflt).g.hi = q11EdgeS005G039082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G039082PE.getD 4 dflt).g.hi = N3.frac (1045750698147) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G039082PE.getD 4 dflt).l.lo = q11EdgeS005G039082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G039082PE.getD 4 dflt).l.lo = N3.frac (-115535281257) (1099511627776) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G039082PE.getD 4 dflt).l.hi = q11EdgeS005G039082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G039082PE.getD 4 dflt).l.hi = N3.frac (-231070562511) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G039082PE.getD 4 dflt).a.lo = q11EdgeS005G039082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G039082PE.getD 4 dflt).a.lo = N3.frac (-1692784085251) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G039082PE.getD 4 dflt).a.hi = q11EdgeS005G039082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G039082PE.getD 4 dflt).a.hi = N3.frac (-1692784085249) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-208320051913216200000 : Int) * (-231070562511 : Int) * (228166476041824796251055489810432 : Int) = (752134868404806079518091846875 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) = N3.frac (752134868404806079518091846875) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-208320051913216200000 : Int) * (-115535281257 : Int) * (114083238020912398125527744905216 : Int) = (376067434207285540975761928125 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge244 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) = N3.frac (376067434207285540975761928125) (114083238020912398125527744905216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-1520220721530650461252421 : Int) * (-1692784085249 : Int) * (1460265446667678696006755134786764800 : Int) = (2573405443472836900167139401371637829 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi) = N3.frac (2573405443472836900167139401371637829) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-1520220721530650461252421 : Int) * (-1692784085251 : Int) * (1460265446667678696006755134786764800 : Int) = (2573405443475877341610200702294142671 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo) = N3.frac (2573405443475877341610200702294142671) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((752134868404806079518091846875 : Int) * 1460265446667678696006755134786764800 + (2573405443472836900167139401371637829 : Int) * 228166476041824796251055489810432) * (1460265446667678696006755134786764800 : Int) = (2578219106630627659076055189191637829 : Int) * 228166476041824796251055489810432 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)) = N3.frac (2578219106630627659076055189191637829) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((376067434207285540975761928125 : Int) * 1460265446667678696006755134786764800 + (2573405443475877341610200702294142671 : Int) * 114083238020912398125527744905216) * (1460265446667678696006755134786764800 : Int) = (2578219106633730596534690454974142671 : Int) * 114083238020912398125527744905216 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)) = N3.frac (2578219106633730596534690454974142671) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G039082P05.g.lo = N3.frac (525534065513) (549755813888) := by simp only [q11EdgeS005G039082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G039082P05.g.hi = N3.frac (1051068131029) (1099511627776) := by simp only [q11EdgeS005G039082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G039082P05.l.lo = N3.frac (54729018365) (2199023255552) := by simp only [q11EdgeS005G039082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G039082P05.l.hi = N3.frac (54729018367) (2199023255552) := by simp only [q11EdgeS005G039082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G039082P05.a.lo = N3.frac (-1696968542333) (1099511627776) := by simp only [q11EdgeS005G039082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G039082P05.a.hi = N3.frac (-1696968542331) (1099511627776) := by simp only [q11EdgeS005G039082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G039082PE.getD 5 dflt).g.lo = q11EdgeS005G039082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G039082PE.getD 5 dflt).g.lo = N3.frac (525534065513) (549755813888) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G039082PE.getD 5 dflt).g.hi = q11EdgeS005G039082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G039082PE.getD 5 dflt).g.hi = N3.frac (1051068131029) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G039082PE.getD 5 dflt).l.lo = q11EdgeS005G039082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G039082PE.getD 5 dflt).l.lo = N3.frac (54729018365) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G039082PE.getD 5 dflt).l.hi = q11EdgeS005G039082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G039082PE.getD 5 dflt).l.hi = N3.frac (54729018367) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G039082PE.getD 5 dflt).a.lo = q11EdgeS005G039082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G039082PE.getD 5 dflt).a.lo = N3.frac (-1696968542333) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G039082PE.getD 5 dflt).a.hi = q11EdgeS005G039082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G039082PE.getD 5 dflt).a.hi = N3.frac (-1696968542331) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-208320051913216200000 : Int) * (54729018367 : Int) * (228166476041824796251055489810432 : Int) = (-178142999177700045310030396875 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) = N3.frac (-178142999177700045310030396875) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-208320051913216200000 : Int) * (54729018365 : Int) * (228166476041824796251055489810432 : Int) = (-178142999171190043687742390625 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) = N3.frac (-178142999171190043687742390625) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-1520220721530650461252421 : Int) * (-1696968542331 : Int) * (1460265446667678696006755134786764800 : Int) = (2579766741837248980369793661014733351 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi) = N3.frac (2579766741837248980369793661014733351) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-1520220721530650461252421 : Int) * (-1696968542333 : Int) * (1460265446667678696006755134786764800 : Int) = (2579766741840289421812854961937238193 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo) = N3.frac (2579766741840289421812854961937238193) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (112328111282129130462058087291289600 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-178142999177700045310030396875 : Int) * 1460265446667678696006755134786764800 + (2579766741837248980369793661014733351 : Int) * 228166476041824796251055489810432) * (112328111282129130462058087291289600 : Int) = (198355894357116284621523805113441027 : Int) * 228166476041824796251055489810432 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi)) = N3.frac (198355894357116284621523805113441027) (112328111282129130462058087291289600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-178142999171190043687742390625 : Int) * 1460265446667678696006755134786764800 + (2579766741840289421812854961937238193 : Int) * 228166476041824796251055489810432) * (1460265446667678696006755134786764800 : Int) = (2578626626645593805533253410637238193 : Int) * 228166476041824796251055489810432 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo)) = N3.frac (2578626626645593805533253410637238193) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G039082P06.g.lo = N3.frac (1039592657433) (1099511627776) := by simp only [q11EdgeS005G039082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G039082P06.g.hi = N3.frac (519796328727) (549755813888) := by simp only [q11EdgeS005G039082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G039082P06.l.lo = N3.frac (307642451429) (2199023255552) := by simp only [q11EdgeS005G039082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G039082P06.l.hi = N3.frac (307642451463) (2199023255552) := by simp only [q11EdgeS005G039082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G039082P06.a.lo = N3.frac (-850121901919) (549755813888) := by simp only [q11EdgeS005G039082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G039082P06.a.hi = N3.frac (-425060950959) (274877906944) := by simp only [q11EdgeS005G039082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G039082PE.getD 6 dflt).g.lo = q11EdgeS005G039082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G039082PE.getD 6 dflt).g.lo = N3.frac (1039592657433) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G039082PE.getD 6 dflt).g.hi = q11EdgeS005G039082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G039082PE.getD 6 dflt).g.hi = N3.frac (519796328727) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G039082PE.getD 6 dflt).l.lo = q11EdgeS005G039082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G039082PE.getD 6 dflt).l.lo = N3.frac (307642451429) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G039082PE.getD 6 dflt).l.hi = q11EdgeS005G039082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G039082PE.getD 6 dflt).l.hi = N3.frac (307642451463) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G039082PE.getD 6 dflt).a.lo = q11EdgeS005G039082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G039082PE.getD 6 dflt).a.lo = N3.frac (-850121901919) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G039082PE.getD 6 dflt).a.hi = q11EdgeS005G039082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G039082PE.getD 6 dflt).a.hi = N3.frac (-425060950959) (274877906944) := hBridge329.trans hBridge318
  have hInt331 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-208320051913216200000 : Int) * (307642451463 : Int) * (228166476041824796251055489810432 : Int) = (-1001376429054394610886332821875 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) = N3.frac (-1001376429054394610886332821875) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-208320051913216200000 : Int) * (307642451429 : Int) * (228166476041824796251055489810432 : Int) = (-1001376428943724583307436715625 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) = N3.frac (-1001376428943724583307436715625) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-1520220721530650461252421 : Int) * (-425060950959 : Int) * (365066361666919674001688783696691200 : Int) = (646186465561395411125786052401021739 : Int) * 1328103686926332280569800 * 274877906944 := by decide +kernel
  have hBridge345 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi) = N3.frac (646186465561395411125786052401021739) (365066361666919674001688783696691200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-1520220721530650461252421 : Int) * (-850121901919 : Int) * (730132723333839348003377567393382400 : Int) = (1292372931124311042973102755263295899 : Int) * 1328103686926332280569800 * 549755813888 := by decide +kernel
  have hBridge350 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo) = N3.frac (1292372931124311042973102755263295899) (730132723333839348003377567393382400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-1001376429054394610886332821875 : Int) * 365066361666919674001688783696691200 + (646186465561395411125786052401021739 : Int) * 228166476041824796251055489810432) * (365066361666919674001688783696691200 : Int) = (644584263274908379748367919886021739 : Int) * 228166476041824796251055489810432 * 365066361666919674001688783696691200 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi)) = N3.frac (644584263274908379748367919886021739) (365066361666919674001688783696691200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-1001376428943724583307436715625 : Int) * 730132723333839348003377567393382400 + (1292372931124311042973102755263295899 : Int) * 228166476041824796251055489810432) * (730132723333839348003377567393382400 : Int) = (1289168526551691124306518957773295899 : Int) * 228166476041824796251055489810432 * 730132723333839348003377567393382400 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo)) = N3.frac (1289168526551691124306518957773295899) (730132723333839348003377567393382400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G039082P07.g.lo = N3.frac (253288804345) (274877906944) := by simp only [q11EdgeS005G039082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G039082P07.g.hi = N3.frac (1013155217383) (1099511627776) := by simp only [q11EdgeS005G039082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G039082P07.l.lo = N3.frac (267229638019) (1099511627776) := by simp only [q11EdgeS005G039082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G039082P07.l.hi = N3.frac (534459276041) (2199023255552) := by simp only [q11EdgeS005G039082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G039082P07.a.lo = N3.frac (-1702877112569) (1099511627776) := by simp only [q11EdgeS005G039082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G039082P07.a.hi = N3.frac (-1702877112567) (1099511627776) := by simp only [q11EdgeS005G039082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G039082PE.getD 7 dflt).g.lo = q11EdgeS005G039082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G039082PE.getD 7 dflt).g.lo = N3.frac (253288804345) (274877906944) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G039082PE.getD 7 dflt).g.hi = q11EdgeS005G039082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G039082PE.getD 7 dflt).g.hi = N3.frac (1013155217383) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G039082PE.getD 7 dflt).l.lo = q11EdgeS005G039082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G039082PE.getD 7 dflt).l.lo = N3.frac (267229638019) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G039082PE.getD 7 dflt).l.hi = q11EdgeS005G039082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G039082PE.getD 7 dflt).l.hi = N3.frac (534459276041) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G039082PE.getD 7 dflt).a.lo = q11EdgeS005G039082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G039082PE.getD 7 dflt).a.lo = N3.frac (-1702877112569) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G039082PE.getD 7 dflt).a.hi = q11EdgeS005G039082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G039082PE.getD 7 dflt).a.hi = N3.frac (-1702877112567) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-208320051913216200000 : Int) * (534459276041 : Int) * (228166476041824796251055489810432 : Int) = (-1739665377036891675186141628125 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) = N3.frac (-1739665377036891675186141628125) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-208320051913216200000 : Int) * (267229638019 : Int) * (114083238020912398125527744905216 : Int) = (-869832688513563336376354809375 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge388 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) = N3.frac (-869832688513563336376354809375) (114083238020912398125527744905216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-1520220721530650461252421 : Int) * (-1702877112567 : Int) * (1460265446667678696006755134786764800 : Int) = (2588749072744635426046869387018274707 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi) = N3.frac (2588749072744635426046869387018274707) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-1520220721530650461252421 : Int) * (-1702877112569 : Int) * (1460265446667678696006755134786764800 : Int) = (2588749072747675867489930687940779549 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo) = N3.frac (2588749072747675867489930687940779549) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-1739665377036891675186141628125 : Int) * 1460265446667678696006755134786764800 + (2588749072744635426046869387018274707 : Int) * 228166476041824796251055489810432) * (1460265446667678696006755134786764800 : Int) = (2577615214331599319325678080598274707 : Int) * 228166476041824796251055489810432 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi)) = N3.frac (2577615214331599319325678080598274707) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-869832688513563336376354809375 : Int) * 1460265446667678696006755134786764800 + (2588749072747675867489930687940779549 : Int) * 114083238020912398125527744905216) * (1460265446667678696006755134786764800 : Int) = (2577615214334702256784313346380779549 : Int) * 114083238020912398125527744905216 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo)) = N3.frac (2577615214334702256784313346380779549) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G039082P08.g.lo = N3.frac (973226344447) (1099511627776) := by simp only [q11EdgeS005G039082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G039082P08.g.hi = N3.frac (973226344449) (1099511627776) := by simp only [q11EdgeS005G039082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G039082P08.l.lo = N3.frac (370031319491) (1099511627776) := by simp only [q11EdgeS005G039082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G039082P08.l.hi = N3.frac (92507829873) (274877906944) := by simp only [q11EdgeS005G039082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G039082P08.a.lo = N3.frac (-1705040334797) (1099511627776) := by simp only [q11EdgeS005G039082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G039082P08.a.hi = N3.frac (-1705040334795) (1099511627776) := by simp only [q11EdgeS005G039082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G039082PE.getD 8 dflt).g.lo = q11EdgeS005G039082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G039082PE.getD 8 dflt).g.lo = N3.frac (973226344447) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G039082PE.getD 8 dflt).g.hi = q11EdgeS005G039082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G039082PE.getD 8 dflt).g.hi = N3.frac (973226344449) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G039082PE.getD 8 dflt).l.lo = q11EdgeS005G039082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G039082PE.getD 8 dflt).l.lo = N3.frac (370031319491) (1099511627776) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G039082PE.getD 8 dflt).l.hi = q11EdgeS005G039082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G039082PE.getD 8 dflt).l.hi = N3.frac (92507829873) (274877906944) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G039082PE.getD 8 dflt).a.lo = q11EdgeS005G039082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G039082PE.getD 8 dflt).a.lo = N3.frac (-1705040334797) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G039082PE.getD 8 dflt).a.hi = q11EdgeS005G039082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G039082PE.getD 8 dflt).a.hi = N3.frac (-1705040334795) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (28520809505228099531381936226304 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-208320051913216200000 : Int) * (92507829873 : Int) * (28520809505228099531381936226304 : Int) = (-301113061273786443591680353125 : Int) * 6640518434631661402849 * 274877906944 := by decide +kernel
  have hBridge431 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) = N3.frac (-301113061273786443591680353125) (28520809505228099531381936226304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-208320051913216200000 : Int) * (370031319491 : Int) * (114083238020912398125527744905216 : Int) = (-1204452245091890773555577409375 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge436 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) = N3.frac (-1204452245091890773555577409375) (114083238020912398125527744905216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-1520220721530650461252421 : Int) * (-1705040334795 : Int) * (292053089333535739201351026957352960 : Int) = (518407529600183345461589815368857739 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi) = N3.frac (518407529600183345461589815368857739) (292053089333535739201351026957352960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-1520220721530650461252421 : Int) * (-1705040334797 : Int) * (1460265446667678696006755134786764800 : Int) = (2592037648003957168751010377766793537 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo) = N3.frac (2592037648003957168751010377766793537) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (28520809505228099531381936226304 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-301113061273786443591680353125 : Int) * 292053089333535739201351026957352960 + (518407529600183345461589815368857739 : Int) * 28520809505228099531381936226304) * (292053089333535739201351026957352960 : Int) = (515324131852739772279211008552857739 : Int) * 28520809505228099531381936226304 * 292053089333535739201351026957352960 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi)) = N3.frac (515324131852739772279211008552857739) (292053089333535739201351026957352960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-1204452245091890773555577409375 : Int) * 1460265446667678696006755134786764800 + (2592037648003957168751010377766793537 : Int) * 114083238020912398125527744905216) * (1460265446667678696006755134786764800 : Int) = (2576620659266780966849498986926793537 : Int) * 114083238020912398125527744905216 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo)) = N3.frac (2576620659266780966849498986926793537) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G039082F00.g.lo = N3.frac (-741751637041) (1099511627776) := by simp only [q11EdgeS005G039082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G039082F00.g.hi = N3.frac (-46359477315) (68719476736) := by simp only [q11EdgeS005G039082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G039082F00.l.lo = N3.frac (-2300364333195) (2199023255552) := by simp only [q11EdgeS005G039082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G039082F00.l.hi = N3.frac (-2300364333193) (2199023255552) := by simp only [q11EdgeS005G039082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G039082F00.a.lo = N3.frac (1639069938983) (1099511627776) := by simp only [q11EdgeS005G039082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G039082F00.a.hi = N3.frac (1639069938985) (1099511627776) := by simp only [q11EdgeS005G039082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G039082FE.getD 0 dflt).g.lo = q11EdgeS005G039082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G039082FE.getD 0 dflt).g.lo = N3.frac (-741751637041) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G039082FE.getD 0 dflt).g.hi = q11EdgeS005G039082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G039082FE.getD 0 dflt).g.hi = N3.frac (-46359477315) (68719476736) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G039082FE.getD 0 dflt).l.lo = q11EdgeS005G039082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G039082FE.getD 0 dflt).l.lo = N3.frac (-2300364333195) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G039082FE.getD 0 dflt).l.hi = q11EdgeS005G039082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G039082FE.getD 0 dflt).l.hi = N3.frac (-2300364333193) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G039082FE.getD 0 dflt).a.lo = q11EdgeS005G039082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G039082FE.getD 0 dflt).a.lo = N3.frac (1639069938983) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G039082FE.getD 0 dflt).a.hi = q11EdgeS005G039082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G039082FE.getD 0 dflt).a.hi = N3.frac (1639069938985) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-208320051913216200000 : Int) * (-2300364333193 : Int) * (228166476041824796251055489810432 : Int) = (7487687770469948872141333228125 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) = N3.frac (7487687770469948872141333228125) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-208320051913216200000 : Int) * (-2300364333195 : Int) * (228166476041824796251055489810432 : Int) = (7487687770476458873763621234375 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) = N3.frac (7487687770476458873763621234375) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-1520220721530650461252421 : Int) * (1639069938985 : Int) * (292053089333535739201351026957352960 : Int) = (-498349617056595185466473559030706537 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi) = N3.frac (-498349617056595185466473559030706537) (292053089333535739201351026957352960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-1520220721530650461252421 : Int) * (1639069938983 : Int) * (1460265446667678696006755134786764800 : Int) = (-2491748085279935485889306494231027843 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo) = N3.frac (-2491748085279935485889306494231027843) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((7487687770469948872141333228125 : Int) * 292053089333535739201351026957352960 + (-498349617056595185466473559030706537 : Int) * 228166476041824796251055489810432) * (292053089333535739201351026957352960 : Int) = (-488765376710393650910132652498706537 : Int) * 228166476041824796251055489810432 * 292053089333535739201351026957352960 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi)) = N3.frac (-488765376710393650910132652498706537) (292053089333535739201351026957352960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((7487687770476458873763621234375 : Int) * 1460265446667678696006755134786764800 + (-2491748085279935485889306494231027843 : Int) * 228166476041824796251055489810432) * (1460265446667678696006755134786764800 : Int) = (-2443826883548886149097219318331027843 : Int) * 228166476041824796251055489810432 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo)) = N3.frac (-2443826883548886149097219318331027843) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G039082F01.g.lo = N3.frac (-990612404073) (1099511627776) := by simp only [q11EdgeS005G039082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G039082F01.g.hi = N3.frac (-495306202035) (549755813888) := by simp only [q11EdgeS005G039082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G039082F01.l.lo = N3.frac (330357215987) (1099511627776) := by simp only [q11EdgeS005G039082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G039082F01.l.hi = N3.frac (660714431977) (2199023255552) := by simp only [q11EdgeS005G039082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G039082F01.a.lo = N3.frac (1704229372827) (1099511627776) := by simp only [q11EdgeS005G039082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G039082F01.a.hi = N3.frac (1704229372829) (1099511627776) := by simp only [q11EdgeS005G039082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G039082FE.getD 1 dflt).g.lo = q11EdgeS005G039082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G039082FE.getD 1 dflt).g.lo = N3.frac (-990612404073) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G039082FE.getD 1 dflt).g.hi = q11EdgeS005G039082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G039082FE.getD 1 dflt).g.hi = N3.frac (-495306202035) (549755813888) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G039082FE.getD 1 dflt).l.lo = q11EdgeS005G039082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G039082FE.getD 1 dflt).l.lo = N3.frac (330357215987) (1099511627776) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G039082FE.getD 1 dflt).l.hi = q11EdgeS005G039082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G039082FE.getD 1 dflt).l.hi = N3.frac (660714431977) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G039082FE.getD 1 dflt).a.lo = q11EdgeS005G039082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G039082FE.getD 1 dflt).a.lo = N3.frac (1704229372827) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G039082FE.getD 1 dflt).a.hi = q11EdgeS005G039082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G039082FE.getD 1 dflt).a.hi = N3.frac (1704229372829) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-208320051913216200000 : Int) * (660714431977 : Int) * (228166476041824796251055489810432 : Int) = (-2150626012019684276284287928125 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) = N3.frac (-2150626012019684276284287928125) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-208320051913216200000 : Int) * (330357215987 : Int) * (114083238020912398125527744905216 : Int) = (-1075313006004959636925427959375 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge532 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) = N3.frac (-1075313006004959636925427959375) (114083238020912398125527744905216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-1520220721530650461252421 : Int) * (1704229372829 : Int) * (1460265446667678696006755134786764800 : Int) = (-2590804806815830292480633006687869009 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi) = N3.frac (-2590804806815830292480633006687869009) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-1520220721530650461252421 : Int) * (1704229372827 : Int) * (1460265446667678696006755134786764800 : Int) = (-2590804806812789851037571705765364167 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo) = N3.frac (-2590804806812789851037571705765364167) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-2150626012019684276284287928125 : Int) * 1460265446667678696006755134786764800 + (-2590804806815830292480633006687869009 : Int) * 228166476041824796251055489810432) * (1460265446667678696006755134786764800 : Int) = (-2604568813292756271848852449427869009 : Int) * 228166476041824796251055489810432 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi)) = N3.frac (-2604568813292756271848852449427869009) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-1075313006004959636925427959375 : Int) * 1460265446667678696006755134786764800 + (-2590804806812789851037571705765364167 : Int) * 114083238020912398125527744905216) * (1460265446667678696006755134786764800 : Int) = (-2604568813289653334390217183645364167 : Int) * 114083238020912398125527744905216 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo)) = N3.frac (-2604568813289653334390217183645364167) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G039082F02.g.lo = N3.frac (-81912233809) (274877906944) := by simp only [q11EdgeS005G039082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G039082F02.g.hi = N3.frac (-327648933845) (1099511627776) := by simp only [q11EdgeS005G039082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G039082F02.l.lo = N3.frac (234901181663) (274877906944) := by simp only [q11EdgeS005G039082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G039082F02.l.hi = N3.frac (1879209454487) (2199023255552) := by simp only [q11EdgeS005G039082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G039082F02.a.lo = N3.frac (1713963272917) (1099511627776) := by simp only [q11EdgeS005G039082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G039082F02.a.hi = N3.frac (1713963272919) (1099511627776) := by simp only [q11EdgeS005G039082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G039082FE.getD 2 dflt).g.lo = q11EdgeS005G039082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G039082FE.getD 2 dflt).g.lo = N3.frac (-81912233809) (274877906944) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G039082FE.getD 2 dflt).g.hi = q11EdgeS005G039082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G039082FE.getD 2 dflt).g.hi = N3.frac (-327648933845) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G039082FE.getD 2 dflt).l.lo = q11EdgeS005G039082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G039082FE.getD 2 dflt).l.lo = N3.frac (234901181663) (274877906944) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G039082FE.getD 2 dflt).l.hi = q11EdgeS005G039082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G039082FE.getD 2 dflt).l.hi = N3.frac (1879209454487) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G039082FE.getD 2 dflt).a.lo = q11EdgeS005G039082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G039082FE.getD 2 dflt).a.lo = N3.frac (1713963272917) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G039082FE.getD 2 dflt).a.hi = q11EdgeS005G039082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G039082FE.getD 2 dflt).a.hi = N3.frac (1713963272919) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-208320051913216200000 : Int) * (1879209454487 : Int) * (228166476041824796251055489810432 : Int) = (-6116828298664664622932673271875 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) = N3.frac (-6116828298664664622932673271875) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (28520809505228099531381936226304 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-208320051913216200000 : Int) * (234901181663 : Int) * (28520809505228099531381936226304 : Int) = (-764603536851749832918664696875 : Int) * 6640518434631661402849 * 274877906944 := by decide +kernel
  have hBridge580 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) = N3.frac (-764603536851749832918664696875) (28520809505228099531381936226304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-1520220721530650461252421 : Int) * (1713963272919 : Int) * (1460265446667678696006755134786764800 : Int) = (-2605602483433957355943176488972486899 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi) = N3.frac (-2605602483433957355943176488972486899) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-1520220721530650461252421 : Int) * (1713963272917 : Int) * (1460265446667678696006755134786764800 : Int) = (-2605602483430916914500115188049982057 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo) = N3.frac (-2605602483430916914500115188049982057) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-6116828298664664622932673271875 : Int) * 1460265446667678696006755134786764800 + (-2605602483433957355943176488972486899 : Int) * 228166476041824796251055489810432) * (1460265446667678696006755134786764800 : Int) = (-2644750184545411209529945597912486899 : Int) * 228166476041824796251055489810432 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi)) = N3.frac (-2644750184545411209529945597912486899) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (28520809505228099531381936226304 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (112328111282129130462058087291289600 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-764603536851749832918664696875 : Int) * 1460265446667678696006755134786764800 + (-2605602483430916914500115188049982057 : Int) * 28520809505228099531381936226304) * (112328111282129130462058087291289600 : Int) = (-203442321885978961995811601579229389 : Int) * 28520809505228099531381936226304 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo)) = N3.frac (-203442321885978961995811601579229389) (112328111282129130462058087291289600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G039082F03.g.lo = N3.frac (102290575963) (137438953472) := by simp only [q11EdgeS005G039082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G039082F03.g.hi = N3.frac (818324608841) (1099511627776) := by simp only [q11EdgeS005G039082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G039082F03.l.lo = N3.frac (2658730698767) (2199023255552) := by simp only [q11EdgeS005G039082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G039082F03.l.hi = N3.frac (2658730699445) (2199023255552) := by simp only [q11EdgeS005G039082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G039082F03.a.lo = N3.frac (1717886878815) (1099511627776) := by simp only [q11EdgeS005G039082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G039082F03.a.hi = N3.frac (1717886878817) (1099511627776) := by simp only [q11EdgeS005G039082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G039082FE.getD 3 dflt).g.lo = q11EdgeS005G039082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G039082FE.getD 3 dflt).g.lo = N3.frac (102290575963) (137438953472) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G039082FE.getD 3 dflt).g.hi = q11EdgeS005G039082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G039082FE.getD 3 dflt).g.hi = N3.frac (818324608841) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G039082FE.getD 3 dflt).l.lo = q11EdgeS005G039082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G039082FE.getD 3 dflt).l.lo = N3.frac (2658730698767) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G039082FE.getD 3 dflt).l.hi = q11EdgeS005G039082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G039082FE.getD 3 dflt).l.hi = N3.frac (2658730699445) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G039082FE.getD 3 dflt).a.lo = q11EdgeS005G039082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G039082FE.getD 3 dflt).a.lo = N3.frac (1717886878815) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G039082FE.getD 3 dflt).a.hi = q11EdgeS005G039082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G039082FE.getD 3 dflt).a.hi = N3.frac (1717886878817) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-208320051913216200000 : Int) * (2658730699445 : Int) * (228166476041824796251055489810432 : Int) = (-8654170583306937779148515765625 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) = N3.frac (-8654170583306937779148515765625) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (17551267387832676634696576139264 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-208320051913216200000 : Int) * (2658730698767 : Int) * (17551267387832676634696576139264 : Int) = (-665705429315388248399452434375 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) = N3.frac (-665705429315388248399452434375) (17551267387832676634696576139264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-1520220721530650461252421 : Int) * (1717886878817 : Int) * (1460265446667678696006755134786764800 : Int) = (-2611567230423216831680722908474865957 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi) = N3.frac (-2611567230423216831680722908474865957) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-1520220721530650461252421 : Int) * (1717886878815 : Int) * (292053089333535739201351026957352960 : Int) = (-522313446084035278047532321510472223 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo) = N3.frac (-522313446084035278047532321510472223) (292053089333535739201351026957352960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-8654170583306937779148515765625 : Int) * 1460265446667678696006755134786764800 + (-2611567230423216831680722908474865957 : Int) * 228166476041824796251055489810432) * (1460265446667678696006755134786764800 : Int) = (-2666953922156381233467273409374865957 : Int) * 228166476041824796251055489810432 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi)) = N3.frac (-2666953922156381233467273409374865957) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (17551267387832676634696576139264 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-665705429315388248399452434375 : Int) * 292053089333535739201351026957352960 + (-522313446084035278047532321510472223 : Int) * 17551267387832676634696576139264) * (292053089333535739201351026957352960 : Int) = (-533390784427843338500899210018472223 : Int) * 17551267387832676634696576139264 * 292053089333535739201351026957352960 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo)) = N3.frac (-533390784427843338500899210018472223) (292053089333535739201351026957352960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G039082F04.g.lo = N3.frac (2297523087585) (1099511627776) := by simp only [q11EdgeS005G039082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G039082F04.g.hi = N3.frac (1148761543795) (549755813888) := by simp only [q11EdgeS005G039082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G039082F04.l.lo = N3.frac (202068141759) (137438953472) := by simp only [q11EdgeS005G039082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G039082F04.l.hi = N3.frac (1616545134073) (1099511627776) := by simp only [q11EdgeS005G039082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G039082F04.a.lo = N3.frac (1720006708793) (1099511627776) := by simp only [q11EdgeS005G039082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G039082F04.a.hi = N3.frac (1720006708795) (1099511627776) := by simp only [q11EdgeS005G039082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G039082FE.getD 4 dflt).g.lo = q11EdgeS005G039082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G039082FE.getD 4 dflt).g.lo = N3.frac (2297523087585) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G039082FE.getD 4 dflt).g.hi = q11EdgeS005G039082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G039082FE.getD 4 dflt).g.hi = N3.frac (1148761543795) (549755813888) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G039082FE.getD 4 dflt).l.lo = q11EdgeS005G039082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G039082FE.getD 4 dflt).l.lo = N3.frac (202068141759) (137438953472) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G039082FE.getD 4 dflt).l.hi = q11EdgeS005G039082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G039082FE.getD 4 dflt).l.hi = N3.frac (1616545134073) (1099511627776) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G039082FE.getD 4 dflt).a.lo = q11EdgeS005G039082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G039082FE.getD 4 dflt).a.lo = N3.frac (1720006708793) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G039082FE.getD 4 dflt).a.hi = q11EdgeS005G039082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G039082FE.getD 4 dflt).a.hi = N3.frac (1720006708795) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-208320051913216200000 : Int) * (1616545134073 : Int) * (114083238020912398125527744905216 : Int) = (-5261855722658506284213055978125 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge671 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.hi) = N3.frac (-5261855722658506284213055978125) (114083238020912398125527744905216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (14260404752614049765690968113152 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-208320051913216200000 : Int) * (202068141759 : Int) * (14260404752614049765690968113152 : Int) = (-657731965331906410425238996875 : Int) * 6640518434631661402849 * 137438953472 := by decide +kernel
  have hBridge676 : (q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.lo) = N3.frac (-657731965331906410425238996875) (14260404752614049765690968113152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-1520220721530650461252421 : Int) * (1720006708795 : Int) * (292053089333535739201351026957352960 : Int) = (-522957967976378858914865063587148539 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.hi) = N3.frac (-522957967976378858914865063587148539) (292053089333535739201351026957352960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-1520220721530650461252421 : Int) * (1720006708793 : Int) * (1460265446667678696006755134786764800 : Int) = (-2614789839878853853131264017013237853 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.lo) = N3.frac (-2614789839878853853131264017013237853) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-5261855722658506284213055978125 : Int) * 292053089333535739201351026957352960 + (-522957967976378858914865063587148539 : Int) * 114083238020912398125527744905216) * (292053089333535739201351026957352960 : Int) = (-536428318626384635002450486891148539 : Int) * 114083238020912398125527744905216 * 292053089333535739201351026957352960 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.hi)) = N3.frac (-536428318626384635002450486891148539) (292053089333535739201351026957352960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (14260404752614049765690968113152 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-657731965331906410425238996875 : Int) * 1460265446667678696006755134786764800 + (-2614789839878853853131264017013237853 : Int) * 14260404752614049765690968113152) * (1460265446667678696006755134786764800 : Int) = (-2682141593128841069558808490293237853 : Int) * 14260404752614049765690968113152 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.lo)) = N3.frac (-2682141593128841069558808490293237853) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G039082E0.g.lo = N3.frac (431776007393) (1099511627776) := by simp only [q11EdgeS005G039082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G039082E0.g.hi = N3.frac (431776007399) (1099511627776) := by simp only [q11EdgeS005G039082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G039082E0.l.lo = N3.frac (-4136509043359) (2199023255552) := by simp only [q11EdgeS005G039082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G039082E0.l.hi = N3.frac (-4136509043289) (2199023255552) := by simp only [q11EdgeS005G039082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G039082E0.a.lo = N3.frac (-1523249997235) (1099511627776) := by simp only [q11EdgeS005G039082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G039082E0.a.hi = N3.frac (-1523249997233) (1099511627776) := by simp only [q11EdgeS005G039082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-208320051913216200000 : Int) * (-4136509043289 : Int) * (228166476041824796251055489810432 : Int) = (13464340291210199336203376278125 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) = N3.frac (13464340291210199336203376278125) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-208320051913216200000 : Int) * (-4136509043359 : Int) * (228166476041824796251055489810432 : Int) = (13464340291438049392983456496875 : Int) * 6640518434631661402849 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) = N3.frac (13464340291438049392983456496875) (228166476041824796251055489810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-1520220721530650461252421 : Int) * (-1523249997233 : Int) * (1460265446667678696006755134786764800 : Int) = (2315676209865112578627440461964551093 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi) = N3.frac (2315676209865112578627440461964551093) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-1520220721530650461252421 : Int) * (-1523249997235 : Int) * (292053089333535739201351026957352960 : Int) = (463135241973630604014100352577411187 : Int) * 1328103686926332280569800 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo) = N3.frac (463135241973630604014100352577411187) (292053089333535739201351026957352960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((13464340291210199336203376278125 : Int) * 1460265446667678696006755134786764800 + (2315676209865112578627440461964551093 : Int) * 228166476041824796251055489810432) * (1460265446667678696006755134786764800 : Int) = (2401847987728857854379142070144551093 : Int) * 228166476041824796251055489810432 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)) = N3.frac (2401847987728857854379142070144551093) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (228166476041824796251055489810432 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((13464340291438049392983456496875 : Int) * 292053089333535739201351026957352960 + (463135241973630604014100352577411187 : Int) * 228166476041824796251055489810432) * (292053089333535739201351026957352960 : Int) = (480369597546671307237119176893411187 : Int) * 228166476041824796251055489810432 * 292053089333535739201351026957352960 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)) = N3.frac (480369597546671307237119176893411187) (292053089333535739201351026957352960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G039082E2.g.lo = N3.frac (506248648955) (1099511627776) := by simp only [q11EdgeS005G039082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G039082E2.g.hi = N3.frac (253124324479) (549755813888) := by simp only [q11EdgeS005G039082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G039082E2.l.lo = N3.frac (841640094699) (1099511627776) := by simp only [q11EdgeS005G039082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G039082E2.l.hi = N3.frac (210410023675) (274877906944) := by simp only [q11EdgeS005G039082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G039082E2.a.lo = N3.frac (-428184549163) (274877906944) := by simp only [q11EdgeS005G039082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G039082E2.a.hi = N3.frac (-856369098325) (549755813888) := by simp only [q11EdgeS005G039082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (28520809505228099531381936226304 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-208320051913216200000 : Int) * (210410023675 : Int) * (28520809505228099531381936226304 : Int) = (-684884797734953901365523984375 : Int) * 6640518434631661402849 * 274877906944 := by decide +kernel
  have hBridge743 : (q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.hi) = N3.frac (-684884797734953901365523984375) (28520809505228099531381936226304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-208320051913216200000 : Int) * (841640094699 : Int) * (114083238020912398125527744905216 : Int) = (-2739539190936560604650951934375 : Int) * 6640518434631661402849 * 1099511627776 := by decide +kernel
  have hBridge748 : (q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.lo) = N3.frac (-2739539190936560604650951934375) (114083238020912398125527744905216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (2246562225642582609241161745825792 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-1520220721530650461252421 : Int) * (-856369098325 : Int) * (2246562225642582609241161745825792 : Int) = (4005753995545181690318403452287061 : Int) * 1328103686926332280569800 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.hi) = N3.frac (4005753995545181690318403452287061) (2246562225642582609241161745825792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (1328103686926332280569800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-1520220721530650461252421 : Int) * (-428184549163 : Int) * (365066361666919674001688783696691200 : Int) = (650935024276852135037505886227273623 : Int) * 1328103686926332280569800 * 274877906944 := by decide +kernel
  have hBridge758 : (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.lo) = N3.frac (650935024276852135037505886227273623) (365066361666919674001688783696691200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (28520809505228099531381936226304 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (2246562225642582609241161745825792 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (29205308933353573920135102695735296 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-684884797734953901365523984375 : Int) * 2246562225642582609241161745825792 + (4005753995545181690318403452287061 : Int) * 28520809505228099531381936226304) * (29205308933353573920135102695735296 : Int) = (51373479909206769179140948319731793 : Int) * 28520809505228099531381936226304 * 2246562225642582609241161745825792 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.hi)) = N3.frac (51373479909206769179140948319731793) (29205308933353573920135102695735296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (114083238020912398125527744905216 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (28082027820532282615514521822822400 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-2739539190936560604650951934375 : Int) * 365066361666919674001688783696691200 + (650935024276852135037505886227273623 : Int) * 114083238020912398125527744905216) * (28082027820532282615514521822822400 : Int) = (49397576835835010854047910772097971 : Int) * 114083238020912398125527744905216 * 365066361666919674001688783696691200 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.lo)) = N3.frac (49397576835835010854047910772097971) (28082027820532282615514521822822400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (146026544666767869600675513478676480 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((255018714029953249663073155767759053 : Int) * 1460265446667678696006755134786764800 - (2565644942659145218338072861513795799 : Int) * 146026544666767869600675513478676480) * (1460265446667678696006755134786764800 : Int) = (-15457802359612721707341303836205269 : Int) * 146026544666767869600675513478676480 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))) = N3.frac (-15457802359612721707341303836205269) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((637546785075695314531426518700023843 : Int) * 1460265446667678696006755134786764800 - (2565644942656063112884628917351290957 : Int) * 365066361666919674001688783696691200) * (292053089333535739201351026957352960 : Int) = (-3091560470656370951784568510239117 : Int) * 365066361666919674001688783696691200 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))) = N3.frac (-3091560470656370951784568510239117) (292053089333535739201351026957352960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-15457802359612721707341303836205269 : Int) * (136899885625094877750633293886259200000000000000 : Int) = (-108204616517289051951389126853436883 : Int) * 93750000000 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)))) = N3.frac (-108204616517289051951389126853436883) (136899885625094877750633293886259200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (9126659041672991850042219592417280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-3091560470656370951784568510239117 : Int) * (9126659041672991850042219592417280000000000000 : Int) = (-7213641098198198887497326523891273 : Int) * 93750000000 * 292053089333535739201351026957352960 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)))) = N3.frac (-7213641098198198887497326523891273) (9126659041672991850042219592417280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 136899885625094877750633293886259200000000000000 + (-108204616517289051951389126853436883 : Int) * 1) * (136899885625094877750633293886259200000000000000 : Int) = (-108204616517289051951389126853436883 : Int) * 1 * 136899885625094877750633293886259200000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) = N3.frac (-108204616517289051951389126853436883) (136899885625094877750633293886259200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (9126659041672991850042219592417280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (9126659041672991850042219592417280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 9126659041672991850042219592417280000000000000 + (-7213641098198198887497326523891273 : Int) * 1) * (9126659041672991850042219592417280000000000000 : Int) = (-7213641098198198887497326523891273 : Int) * 1 * 9126659041672991850042219592417280000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) = N3.frac (-7213641098198198887497326523891273) (9126659041672991850042219592417280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((2565644942656063112884628917351290957 : Int) * 730132723333839348003377567393382400 - (1286528003237656158374010617335136549 : Int) * 1460265446667678696006755134786764800) * (1460265446667678696006755134786764800 : Int) = (-7411063819249203863392317318982141 : Int) * 1460265446667678696006755134786764800 * 730132723333839348003377567393382400 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))) = N3.frac (-7411063819249203863392317318982141) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (22816647604182479625105548981043200 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((2565644942659145218338072861513795799 : Int) * 22816647604182479625105548981043200 - (40204000101128597051477770164183879 : Int) * 1460265446667678696006755134786764800) * (1460265446667678696006755134786764800 : Int) = (-7411063813084992956504428993972457 : Int) * 1460265446667678696006755134786764800 * 22816647604182479625105548981043200 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))) = N3.frac (-7411063813084992956504428993972457) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-7411063819249203863392317318982141 : Int) * (1 : Int) = (0 : Int) * 1 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-7411063813084992956504428993972457 : Int) * (1 : Int) = (0 : Int) * 1 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-108204616517289051951389126853436883 : Int) * 1 + (0 : Int) * 136899885625094877750633293886259200000000000000) * (136899885625094877750633293886259200000000000000 : Int) = (-108204616517289051951389126853436883 : Int) * 136899885625094877750633293886259200000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))))) = N3.frac (-108204616517289051951389126853436883) (136899885625094877750633293886259200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (9126659041672991850042219592417280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (9126659041672991850042219592417280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-7213641098198198887497326523891273 : Int) * 1 + (0 : Int) * 9126659041672991850042219592417280000000000000) * (9126659041672991850042219592417280000000000000 : Int) = (-7213641098198198887497326523891273 : Int) * 9126659041672991850042219592417280000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))))) = N3.frac (-7213641098198198887497326523891273) (9126659041672991850042219592417280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (22816647604182479625105548981043200 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (146026544666767869600675513478676480 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((40204000101128597051477770164183879 : Int) * 730132723333839348003377567393382400 - (1288325718301046083079734208068587043 : Int) * 22816647604182479625105548981043200) * (146026544666767869600675513478676480 : Int) = (-359543012986195486489112562940583 : Int) * 22816647604182479625105548981043200 * 730132723333839348003377567393382400 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo))) = N3.frac (-359543012986195486489112562940583) (146026544666767869600675513478676480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((1286528003237656158374010617335136549 : Int) * 365066361666919674001688783696691200 - (644162859149752515176506117993667311 : Int) * 730132723333839348003377567393382400) * (730132723333839348003377567393382400 : Int) = (-1797715061848871979001618652198073 : Int) * 730132723333839348003377567393382400 * 365066361666919674001688783696691200 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi))) = N3.frac (-1797715061848871979001618652198073) (730132723333839348003377567393382400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (146026544666767869600675513478676480 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (2190398170001518044010132702180147200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-359543012986195486489112562940583 : Int) * (2190398170001518044010132702180147200000000000 : Int) = (-1548949502468288978024122848825181689765499 : Int) * 15000000000 * 146026544666767869600675513478676480 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)))) = N3.frac (-1548949502468288978024122848825181689765499) (2190398170001518044010132702180147200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (3650663616669196740016887836966912000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-1797715061848871979001618652198073 : Int) * (3650663616669196740016887836966912000000000000 : Int) = (-2581582499687802371244452670885316828616823 : Int) * 15000000000 * 730132723333839348003377567393382400 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)))) = N3.frac (-2581582499687802371244452670885316828616823) (3650663616669196740016887836966912000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (2190398170001518044010132702180147200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (91266590416729918500422195924172800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-108204616517289051951389126853436883 : Int) * 2190398170001518044010132702180147200000000000 + (-1548949502468288978024122848825181689765499 : Int) * 136899885625094877750633293886259200000000000000) * (91266590416729918500422195924172800000000000000 : Int) = (-64539562674981785095864486668641988309187047 : Int) * 136899885625094877750633293886259200000000000000 * 2190398170001518044010132702180147200000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo))))) = N3.frac (-64539562674981785095864486668641988309187047) (91266590416729918500422195924172800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (9126659041672991850042219592417280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (3650663616669196740016887836966912000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (18253318083345983700084439184834560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-7213641098198198887497326523891273 : Int) * 3650663616669196740016887836966912000000000000 + (-2581582499687802371244452670885316828616823 : Int) * 9126659041672991850042219592417280000000000000) * (18253318083345983700084439184834560000000000000 : Int) = (-12907912512866294052618661129421237190866661 : Int) * 9126659041672991850042219592417280000000000000 * 3650663616669196740016887836966912000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi))))) = N3.frac (-12907912512866294052618661129421237190866661) (18253318083345983700084439184834560000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((644162859149752515176506117993667311 : Int) * 1460265446667678696006755134786764800 - (2578219106633730596534690454974142671 : Int) * 365066361666919674001688783696691200) * (1460265446667678696006755134786764800 : Int) = (-1567670034720535828665982999473427 : Int) * 365066361666919674001688783696691200 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo))) = N3.frac (-1567670034720535828665982999473427) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((1288325718301046083079734208068587043 : Int) * 1460265446667678696006755134786764800 - (2578219106630627659076055189191637829 : Int) * 730132723333839348003377567393382400) * (1460265446667678696006755134786764800 : Int) = (-1567670028535492916586773054463743 : Int) * 730132723333839348003377567393382400 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi))) = N3.frac (-1567670028535492916586773054463743) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-1567670034720535828665982999473427 : Int) * (547599542500379511002533175545036800000000000000 : Int) = (-324412280212115064767274350534058446113660883 : Int) * 375000000000 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)))) = N3.frac (-324412280212115064767274350534058446113660883) (547599542500379511002533175545036800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-1567670028535492916586773054463743 : Int) * (547599542500379511002533175545036800000000000000 : Int) = (-324412278932187637516876804619664756629882047 : Int) * 375000000000 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)))) = N3.frac (-324412278932187637516876804619664756629882047) (547599542500379511002533175545036800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (91266590416729918500422195924172800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (109519908500075902200506635109007360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-64539562674981785095864486668641988309187047 : Int) * 547599542500379511002533175545036800000000000000 + (-324412280212115064767274350534058446113660883 : Int) * 91266590416729918500422195924172800000000000000) * (109519908500075902200506635109007360000000000000 : Int) = (-142329931252401155068492254109182075193756633 : Int) * 91266590416729918500422195924172800000000000000 * 547599542500379511002533175545036800000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo))))) = N3.frac (-142329931252401155068492254109182075193756633) (109519908500075902200506635109007360000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (18253318083345983700084439184834560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-12907912512866294052618661129421237190866661 : Int) * 547599542500379511002533175545036800000000000000 + (-324412278932187637516876804619664756629882047 : Int) * 18253318083345983700084439184834560000000000000) * (547599542500379511002533175545036800000000000000 : Int) = (-711649654318176459095436638502301872355881877 : Int) * 18253318083345983700084439184834560000000000000 * 547599542500379511002533175545036800000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi))))) = N3.frac (-711649654318176459095436638502301872355881877) (547599542500379511002533175545036800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((2578219106630627659076055189191637829 : Int) * 1460265446667678696006755134786764800 - (2578626626645593805533253410637238193 : Int) * 1460265446667678696006755134786764800) * (365066361666919674001688783696691200 : Int) = (-101880003741536614299555361400091 : Int) * 1460265446667678696006755134786764800 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo))) = N3.frac (-101880003741536614299555361400091) (365066361666919674001688783696691200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (112328111282129130462058087291289600 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (36506636166691967400168878369669120 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((2578219106633730596534690454974142671 : Int) * 112328111282129130462058087291289600 - (198355894357116284621523805113441027 : Int) * 1460265446667678696006755134786764800) * (36506636166691967400168878369669120 : Int) = (-10188000219527588627975287514767 : Int) * 1460265446667678696006755134786764800 * 112328111282129130462058087291289600 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi))) = N3.frac (-10188000219527588627975287514767) (36506636166691967400168878369669120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (912665904167299185004221959241728000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-101880003741536614299555361400091 : Int) * (912665904167299185004221959241728000000000000 : Int) = (-177172173611156732001971117415702815476389 : Int) * 7500000000 * 365066361666919674001688783696691200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo)))) = N3.frac (-177172173611156732001971117415702815476389) (912665904167299185004221959241728000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (36506636166691967400168878369669120 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (273799771250189755501266587772518400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-10188000219527588627975287514767 : Int) * (273799771250189755501266587772518400000000000 : Int) = (-53151651276649834406594878528718814520979 : Int) * 7500000000 * 36506636166691967400168878369669120 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi)))) = N3.frac (-53151651276649834406594878528718814520979) (273799771250189755501266587772518400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (109519908500075902200506635109007360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (912665904167299185004221959241728000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (109519908500075902200506635109007360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-142329931252401155068492254109182075193756633 : Int) * 912665904167299185004221959241728000000000000 + (-177172173611156732001971117415702815476389 : Int) * 109519908500075902200506635109007360000000000000) * (109519908500075902200506635109007360000000000000 : Int) = (-163590592085739962908728788199066413050923313 : Int) * 109519908500075902200506635109007360000000000000 * 912665904167299185004221959241728000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo))))) = N3.frac (-163590592085739962908728788199066413050923313) (109519908500075902200506635109007360000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (273799771250189755501266587772518400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-711649654318176459095436638502301872355881877 : Int) * 273799771250189755501266587772518400000000000 + (-53151651276649834406594878528718814520979 : Int) * 547599542500379511002533175545036800000000000000) * (547599542500379511002533175545036800000000000000 : Int) = (-817952956871476127908626395559739501397839877 : Int) * 547599542500379511002533175545036800000000000000 * 273799771250189755501266587772518400000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi))))) = N3.frac (-817952956871476127908626395559739501397839877) (547599542500379511002533175545036800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (112328111282129130462058087291289600 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((198355894357116284621523805113441027 : Int) * 730132723333839348003377567393382400 - (1289168526551691124306518957773295899 : Int) * 112328111282129130462058087291289600) * (1460265446667678696006755134786764800 : Int) = (289573539129451466771550928141553 : Int) * 112328111282129130462058087291289600 * 730132723333839348003377567393382400 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo))) = N3.frac (289573539129451466771550928141553) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((2578626626645593805533253410637238193 : Int) * 365066361666919674001688783696691200 - (644584263274908379748367919886021739 : Int) * 1460265446667678696006755134786764800) * (1460265446667678696006755134786764800 : Int) = (289573545960286539781731093151237 : Int) * 1460265446667678696006755134786764800 * 365066361666919674001688783696691200 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi))) = N3.frac (289573545960286539781731093151237) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (289573539129451466771550928141553 : Int) * (136899885625094877750633293886259200000000000000 : Int) = (23285969720370189272184432048469013013817643 : Int) * 93750000000 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo)))) = N3.frac (23285969720370189272184432048469013013817643) (136899885625094877750633293886259200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (289573545960286539781731093151237 : Int) * (136899885625094877750633293886259200000000000000 : Int) = (23285970269669752875784663742259081598443847 : Int) * 93750000000 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi)))) = N3.frac (23285970269669752875784663742259081598443847) (136899885625094877750633293886259200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (109519908500075902200506635109007360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (182533180833459837000844391848345600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-163590592085739962908728788199066413050923313 : Int) * 136899885625094877750633293886259200000000000000 + (23285969720370189272184432048469013013817643 : Int) * 109519908500075902200506635109007360000000000000) * (182533180833459837000844391848345600000000000000 : Int) = (-241603027182406352484968737600485337733115331 : Int) * 109519908500075902200506635109007360000000000000 * 136899885625094877750633293886259200000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo))))) = N3.frac (-241603027182406352484968737600485337733115331) (182533180833459837000844391848345600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-817952956871476127908626395559739501397839877 : Int) * 136899885625094877750633293886259200000000000000 + (23285970269669752875784663742259081598443847 : Int) * 547599542500379511002533175545036800000000000000) * (547599542500379511002533175545036800000000000000 : Int) = (-724809075792797116405487740590703175004064489 : Int) * 547599542500379511002533175545036800000000000000 * 136899885625094877750633293886259200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi))))) = N3.frac (-724809075792797116405487740590703175004064489) (547599542500379511002533175545036800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (112328111282129130462058087291289600 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((644584263274908379748367919886021739 : Int) * 1460265446667678696006755134786764800 - (2577615214334702256784313346380779549 : Int) * 365066361666919674001688783696691200) * (112328111282129130462058087291289600 : Int) = (55526058840866323781410243331339 : Int) * 365066361666919674001688783696691200 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo))) = N3.frac (55526058840866323781410243331339) (112328111282129130462058087291289600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((1289168526551691124306518957773295899 : Int) * 1460265446667678696006755134786764800 - (2577615214331599319325678080598274707 : Int) * 730132723333839348003377567393382400) * (1460265446667678696006755134786764800 : Int) = (721838771782929287359834948317091 : Int) * 730132723333839348003377567393382400 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi))) = N3.frac (721838771782929287359834948317091) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (112328111282129130462058087291289600 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (10530760432699605980817945683558400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (55526058840866323781410243331339 : Int) * (10530760432699605980817945683558400000000000000 : Int) = (5205568016275691795666343988531621006668661 : Int) * 93750000000 * 112328111282129130462058087291289600 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo)))) = N3.frac (5205568016275691795666343988531621006668661) (10530760432699605980817945683558400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (721838771782929287359834948317091 : Int) * (136899885625094877750633293886259200000000000000 : Int) = (67672384853927781918201597117367446301682909 : Int) * 93750000000 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi)))) = N3.frac (67672384853927781918201597117367446301682909) (136899885625094877750633293886259200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (182533180833459837000844391848345600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (10530760432699605980817945683558400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-241603027182406352484968737600485337733115331 : Int) * 10530760432699605980817945683558400000000000000 + (5205568016275691795666343988531621006668661 : Int) * 182533180833459837000844391848345600000000000000) * (547599542500379511002533175545036800000000000000 : Int) = (-454119544700883084080256325397811720852575621 : Int) * 182533180833459837000844391848345600000000000000 * 10530760432699605980817945683558400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo))))) = N3.frac (-454119544700883084080256325397811720852575621) (547599542500379511002533175545036800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-724809075792797116405487740590703175004064489 : Int) * 136899885625094877750633293886259200000000000000 + (67672384853927781918201597117367446301682909 : Int) * 547599542500379511002533175545036800000000000000) * (547599542500379511002533175545036800000000000000 : Int) = (-454119536377085988732681352121233389797332853 : Int) * 547599542500379511002533175545036800000000000000 * 136899885625094877750633293886259200000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi))))) = N3.frac (-454119536377085988732681352121233389797332853) (547599542500379511002533175545036800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (146026544666767869600675513478676480 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((2577615214331599319325678080598274707 : Int) * 1460265446667678696006755134786764800 - (2576620659266780966849498986926793537 : Int) * 1460265446667678696006755134786764800) * (146026544666767869600675513478676480 : Int) = (99455506481835247617909367148117 : Int) * 1460265446667678696006755134786764800 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))) = N3.frac (99455506481835247617909367148117) (146026544666767869600675513478676480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((2577615214334702256784313346380779549 : Int) * 292053089333535739201351026957352960 - (515324131852739772279211008552857739 : Int) * 1460265446667678696006755134786764800) * (730132723333839348003377567393382400 : Int) = (497277535501697694129151808245427 : Int) * 1460265446667678696006755134786764800 * 292053089333535739201351026957352960 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))) = N3.frac (497277535501697694129151808245427) (730132723333839348003377567393382400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (146026544666767869600675513478676480 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (13689988562509487775063329388625920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (99455506481835247617909367148117 : Int) * (13689988562509487775063329388625920000000000000 : Int) = (9323953732572598957697167922518059382851883 : Int) * 93750000000 * 146026544666767869600675513478676480 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo)))) = N3.frac (9323953732572598957697167922518059382851883) (13689988562509487775063329388625920000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (68449942812547438875316646943129600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (497277535501697694129151808245427 : Int) * (68449942812547438875316646943129600000000000000 : Int) = (46619768952786881289106284328879629441754573 : Int) * 93750000000 * 730132723333839348003377567393382400 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi)))) = N3.frac (46619768952786881289106284328879629441754573) (68449942812547438875316646943129600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (13689988562509487775063329388625920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-454119544700883084080256325397811720852575621 : Int) * 13689988562509487775063329388625920000000000000 + (9323953732572598957697167922518059382851883 : Int) * 547599542500379511002533175545036800000000000000) * (547599542500379511002533175545036800000000000000 : Int) = (-81161395397979125772369608497089345538500301 : Int) * 547599542500379511002533175545036800000000000000 * 13689988562509487775063329388625920000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))))) = N3.frac (-81161395397979125772369608497089345538500301) (547599542500379511002533175545036800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (68449942812547438875316646943129600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (182533180833459837000844391848345600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-454119536377085988732681352121233389797332853 : Int) * 68449942812547438875316646943129600000000000000 + (46619768952786881289106284328879629441754573 : Int) * 547599542500379511002533175545036800000000000000) * (182533180833459837000844391848345600000000000000 : Int) = (-27053794918263646139943692496732118087765423 : Int) * 547599542500379511002533175545036800000000000000 * 68449942812547438875316646943129600000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))))) = N3.frac (-27053794918263646139943692496732118087765423) (182533180833459837000844391848345600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-2604568813292756271848852449427869009 : Int) * 1460265446667678696006755134786764800 - (-2443826883548886149097219318331027843 : Int) * 1460265446667678696006755134786764800) * (730132723333839348003377567393382400 : Int) = (-80370964871935061375816565548420583 : Int) * 1460265446667678696006755134786764800 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo))) = N3.frac (-80370964871935061375816565548420583) (730132723333839348003377567393382400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-2604568813289653334390217183645364167 : Int) * 292053089333535739201351026957352960 - (-488765376710393650910132652498706537 : Int) * 1460265446667678696006755134786764800) * (730132723333839348003377567393382400 : Int) = (-80370964868842539919776960575915741 : Int) * 1460265446667678696006755134786764800 * 292053089333535739201351026957352960 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi))) = N3.frac (-80370964868842539919776960575915741) (730132723333839348003377567393382400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (45633295208364959250211097962086400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-80370964871935061375816565548420583 : Int) * (45633295208364959250211097962086400000000000000 : Int) = (-3908952809669229384964415141731526324209767051 : Int) * 187500000000 * 730132723333839348003377567393382400 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo)))) = N3.frac (-3908952809669229384964415141731526324209767051) (45633295208364959250211097962086400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-80370964868842539919776960575915741 : Int) * (136899885625094877750633293886259200000000000000 : Int) = (-11726858428556461006364774385989346297322091131 : Int) * 187500000000 * 730132723333839348003377567393382400 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi)))) = N3.frac (-11726858428556461006364774385989346297322091131) (136899885625094877750633293886259200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (45633295208364959250211097962086400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (45633295208364959250211097962086400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 45633295208364959250211097962086400000000000000 + (-3908952809669229384964415141731526324209767051 : Int) * 1) * (45633295208364959250211097962086400000000000000 : Int) = (-3908952809669229384964415141731526324209767051 : Int) * 1 * 45633295208364959250211097962086400000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo))))) = N3.frac (-3908952809669229384964415141731526324209767051) (45633295208364959250211097962086400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 136899885625094877750633293886259200000000000000 + (-11726858428556461006364774385989346297322091131 : Int) * 1) * (136899885625094877750633293886259200000000000000 : Int) = (-11726858428556461006364774385989346297322091131 : Int) * 1 * 136899885625094877750633293886259200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi))))) = N3.frac (-11726858428556461006364774385989346297322091131) (136899885625094877750633293886259200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-2644750184545411209529945597912486899 : Int) * 1460265446667678696006755134786764800 - (-2604568813289653334390217183645364167 : Int) * 1460265446667678696006755134786764800) * (365066361666919674001688783696691200 : Int) = (-10045342813939468784932103566780683 : Int) * 1460265446667678696006755134786764800 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo))) = N3.frac (-10045342813939468784932103566780683) (365066361666919674001688783696691200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (112328111282129130462058087291289600 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (182533180833459837000844391848345600 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-203442321885978961995811601579229389 : Int) * 1460265446667678696006755134786764800 - (-2604568813292756271848852449427869009 : Int) * 112328111282129130462058087291289600) * (182533180833459837000844391848345600 : Int) = (-5022671403121279262087296387764131 : Int) * 112328111282129130462058087291289600 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi))) = N3.frac (-5022671403121279262087296387764131) (182533180833459837000844391848345600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (36506636166691967400168878369669120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-10045342813939468784932103566780683 : Int) * (36506636166691967400168878369669120000000000000 : Int) = (-218345128005704933825778525819470855844245941 : Int) * 300000000000 * 365066361666919674001688783696691200 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo)))) = N3.frac (-218345128005704933825778525819470855844245941) (36506636166691967400168878369669120000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (182533180833459837000844391848345600 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (54759954250037951100253317554503680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-5022671403121279262087296387764131 : Int) * (54759954250037951100253317554503680000000000000 : Int) = (-327517691757607848205509816515623082909537111 : Int) * 300000000000 * 182533180833459837000844391848345600 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi)))) = N3.frac (-327517691757607848205509816515623082909537111) (54759954250037951100253317554503680000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (45633295208364959250211097962086400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (36506636166691967400168878369669120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (182533180833459837000844391848345600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-3908952809669229384964415141731526324209767051 : Int) * 36506636166691967400168878369669120000000000000 + (-218345128005704933825778525819470855844245941 : Int) * 45633295208364959250211097962086400000000000000) * (182533180833459837000844391848345600000000000000 : Int) = (-16727536878705442208986553196023459576060297909 : Int) * 45633295208364959250211097962086400000000000000 * 36506636166691967400168878369669120000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo))))) = N3.frac (-16727536878705442208986553196023459576060297909) (182533180833459837000844391848345600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (136899885625094877750633293886259200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (54759954250037951100253317554503680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (91266590416729918500422195924172800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-11726858428556461006364774385989346297322091131 : Int) * 54759954250037951100253317554503680000000000000 + (-327517691757607848205509816515623082909537111 : Int) * 136899885625094877750633293886259200000000000000) * (91266590416729918500422195924172800000000000000 : Int) = (-8363768438633653751252365951518936003063955939 : Int) * 136899885625094877750633293886259200000000000000 * 54759954250037951100253317554503680000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi))))) = N3.frac (-8363768438633653751252365951518936003063955939) (91266590416729918500422195924172800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (112328111282129130462058087291289600 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (14602654466676786960067551347867648 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-2666953922156381233467273409374865957 : Int) * 112328111282129130462058087291289600 - (-203442321885978961995811601579229389 : Int) * 1460265446667678696006755134786764800) * (14602654466676786960067551347867648 : Int) = (-222037376386547275217225888448839 : Int) * 1460265446667678696006755134786764800 * 112328111282129130462058087291289600 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo))) = N3.frac (-222037376386547275217225888448839) (14602654466676786960067551347867648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (182533180833459837000844391848345600 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-533390784427843338500899210018472223 : Int) * 1460265446667678696006755134786764800 - (-2644750184545411209529945597912486899 : Int) * 292053089333535739201351026957352960) * (182533180833459837000844391848345600 : Int) = (-2775467199225685371818806522484277 : Int) * 292053089333535739201351026957352960 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi))) = N3.frac (-2775467199225685371818806522484277) (182533180833459837000844391848345600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (14602654466676786960067551347867648 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (7301327233338393480033775673933824000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-222037376386547275217225888448839 : Int) * (7301327233338393480033775673933824000000000000 : Int) = (-494960965398625373550530274506654320708171 : Int) * 500000000000 * 14602654466676786960067551347867648 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo)))) = N3.frac (-494960965398625373550530274506654320708171) (7301327233338393480033775673933824000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (182533180833459837000844391848345600 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (91266590416729918500422195924172800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-2775467199225685371818806522484277 : Int) * (91266590416729918500422195924172800000000000000 : Int) = (-6187012054985695209708987487455497377545153 : Int) * 500000000000 * 182533180833459837000844391848345600 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi)))) = N3.frac (-6187012054985695209708987487455497377545153) (91266590416729918500422195924172800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (182533180833459837000844391848345600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (7301327233338393480033775673933824000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (22816647604182479625105548981043200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-16727536878705442208986553196023459576060297909 : Int) * 7301327233338393480033775673933824000000000000 + (-494960965398625373550530274506654320708171 : Int) * 182533180833459837000844391848345600000000000000) * (22816647604182479625105548981043200000000000000 : Int) = (-2092488862855050980415664556610765741759750273 : Int) * 182533180833459837000844391848345600000000000000 * 7301327233338393480033775673933824000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo))))) = N3.frac (-2092488862855050980415664556610765741759750273) (22816647604182479625105548981043200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (91266590416729918500422195924172800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (91266590416729918500422195924172800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (22816647604182479625105548981043200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-8363768438633653751252365951518936003063955939 : Int) * 91266590416729918500422195924172800000000000000 + (-6187012054985695209708987487455497377545153 : Int) * 91266590416729918500422195924172800000000000000) * (22816647604182479625105548981043200000000000000 : Int) = (-2092488862672159861615518734751597875110375273 : Int) * 91266590416729918500422195924172800000000000000 * 91266590416729918500422195924172800000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi))))) = N3.frac (-2092488862672159861615518734751597875110375273) (22816647604182479625105548981043200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (73013272333383934800337756739338240 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-536428318626384635002450486891148539 : Int) * 292053089333535739201351026957352960 - (-533390784427843338500899210018472223 : Int) * 292053089333535739201351026957352960) * (73013272333383934800337756739338240 : Int) = (-759383549635324125387819218169079 : Int) * 292053089333535739201351026957352960 * 292053089333535739201351026957352960 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo))) = N3.frac (-759383549635324125387819218169079) (73013272333383934800337756739338240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (182533180833459837000844391848345600 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-2682141593128841069558808490293237853 : Int) * 1460265446667678696006755134786764800 - (-2666953922156381233467273409374865957 : Int) * 1460265446667678696006755134786764800) * (182533180833459837000844391848345600 : Int) = (-1898458871557479511441885114796487 : Int) * 1460265446667678696006755134786764800 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi))) = N3.frac (-1898458871557479511441885114796487) (182533180833459837000844391848345600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (73013272333383934800337756739338240 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-759383549635324125387819218169079 : Int) * (1 : Int) = (0 : Int) * 1 * 73013272333383934800337756739338240 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (182533180833459837000844391848345600 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-1898458871557479511441885114796487 : Int) * (1 : Int) = (0 : Int) * 1 * 182533180833459837000844391848345600 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (22816647604182479625105548981043200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (22816647604182479625105548981043200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-2092488862855050980415664556610765741759750273 : Int) * 1 + (0 : Int) * 22816647604182479625105548981043200000000000000) * (22816647604182479625105548981043200000000000000 : Int) = (-2092488862855050980415664556610765741759750273 : Int) * 22816647604182479625105548981043200000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo))))) = N3.frac (-2092488862855050980415664556610765741759750273) (22816647604182479625105548981043200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (22816647604182479625105548981043200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (22816647604182479625105548981043200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-2092488862672159861615518734751597875110375273 : Int) * 1 + (0 : Int) * 22816647604182479625105548981043200000000000000) * (22816647604182479625105548981043200000000000000 : Int) = (-2092488862672159861615518734751597875110375273 : Int) * 22816647604182479625105548981043200000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi))))) = N3.frac (-2092488862672159861615518734751597875110375273) (22816647604182479625105548981043200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (146026544666767869600675513478676480 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((255018714029953249663073155767759053 : Int) * 1460265446667678696006755134786764800 - (2576620659266780966849498986926793537 : Int) * 146026544666767869600675513478676480) * (1460265446667678696006755134786764800 : Int) = (-26433518967248470218767429249203007 : Int) * 146026544666767869600675513478676480 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))) = N3.frac (-26433518967248470218767429249203007) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (365066361666919674001688783696691200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((637546785075695314531426518700023843 : Int) * 292053089333535739201351026957352960 - (515324131852739772279211008552857739 : Int) * 365066361666919674001688783696691200) * (1460265446667678696006755134786764800 : Int) = (-26433518960917603270348967964193323 : Int) * 365066361666919674001688783696691200 * 292053089333535739201351026957352960 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))) = N3.frac (-26433518960917603270348967964193323) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (28082027820532282615514521822822400 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((2401847987728857854379142070144551093 : Int) * 28082027820532282615514521822822400 - (49397576835835010854047910772097971 : Int) * 1460265446667678696006755134786764800) * (1460265446667678696006755134786764800 : Int) = (-166826007734562710031349290004543399 : Int) * 1460265446667678696006755134786764800 * 28082027820532282615514521822822400 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.lo))) = N3.frac (-166826007734562710031349290004543399) (1460265446667678696006755134786764800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (29205308933353573920135102695735296 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (22465622256425826092411617458257920 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((480369597546671307237119176893411187 : Int) * 29205308933353573920135102695735296 - (51373479909206769179140948319731793 : Int) * 292053089333535739201351026957352960) * (22465622256425826092411617458257920 : Int) = (-2566553965030491119560792792608211 : Int) * 292053089333535739201351026957352960 * 29205308933353573920135102695735296 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.hi))) = N3.frac (-2566553965030491119560792792608211) (22465622256425826092411617458257920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-26433518967248470218767429249203007 : Int) * 1460265446667678696006755134786764800 + (-166826007734562710031349290004543399 : Int) * 1460265446667678696006755134786764800) * (730132723333839348003377567393382400 : Int) = (-96629763350905590125058359626873203 : Int) * 1460265446667678696006755134786764800 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.lo)))) = N3.frac (-96629763350905590125058359626873203) (730132723333839348003377567393382400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (22465622256425826092411617458257920 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-26433518960917603270348967964193323 : Int) * 22465622256425826092411617458257920 + (-2566553965030491119560792792608211 : Int) * 1460265446667678696006755134786764800) * (730132723333839348003377567393382400 : Int) = (-96629763343949763020900249741863519 : Int) * 1460265446667678696006755134786764800 * 22465622256425826092411617458257920 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.hi)))) = N3.frac (-96629763343949763020900249741863519) (730132723333839348003377567393382400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (2175965080660102808485560320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-208320051913216200000 : Int) * (157148464642155793327314923 : Int) * (2175965080660102808485560320000000000000000 : Int) = (-163685881561680576661177889213884815926763 : Int) * 6640518434631661402849 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G039082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-163685881561680576661177889213884815926763) (2175965080660102808485560320000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (6640518434631661402849 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (17407720645280822467884482560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-208320051913216200000 : Int) * (1257187716482548928405104471 : Int) * (17407720645280822467884482560000000000000000 : Int) = (-1309487051811511612541087053856147933048151 : Int) * 6640518434631661402849 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G039082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-1309487051811511612541087053856147933048151) (17407720645280822467884482560000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (292053089333535739201351026957352960 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (73013272333383934800337756739338240 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-488765376710393650910132652498706537 : Int) * 292053089333535739201351026957352960 - (480369597546671307237119176893411187 : Int) * 292053089333535739201351026957352960) * (73013272333383934800337756739338240 : Int) = (-242283743564266239536812957348029431 : Int) * 292053089333535739201351026957352960 * 292053089333535739201351026957352960 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo))) = N3.frac (-242283743564266239536812957348029431) (73013272333383934800337756739338240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (1460265446667678696006755134786764800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (182533180833459837000844391848345600 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-2443826883548886149097219318331027843 : Int) * 1460265446667678696006755134786764800 - (2401847987728857854379142070144551093 : Int) * 1460265446667678696006755134786764800) * (182533180833459837000844391848345600 : Int) = (-605709358909718000434545173559447367 : Int) * 1460265446667678696006755134786764800 * 1460265446667678696006755134786764800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi))) = N3.frac (-605709358909718000434545173559447367) (182533180833459837000844391848345600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (2175965080660102808485560320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (73013272333383934800337756739338240 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (2228188242595945275889213767680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-163685881561680576661177889213884815926763 : Int) * 73013272333383934800337756739338240 + (-242283743564266239536812957348029431 : Int) * 2175965080660102808485560320000000000000000) * (2228188242595945275889213767680000000000000000 : Int) = (-7561527415359121833865699397935799026850802187 : Int) * 2175965080660102808485560320000000000000000 * 73013272333383934800337756739338240 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)))) = N3.frac (-7561527415359121833865699397935799026850802187) (2228188242595945275889213767680000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (17407720645280822467884482560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (182533180833459837000844391848345600 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (1114094121297972637944606883840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-1309487051811511612541087053856147933048151 : Int) * 182533180833459837000844391848345600 + (-605709358909718000434545173559447367 : Int) * 17407720645280822467884482560000000000000000) * (1114094121297972637944606883840000000000000000 : Int) = (-3780763707630133523198632828035217338564691039 : Int) * 17407720645280822467884482560000000000000000 * 182533180833459837000844391848345600 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)))) = N3.frac (-3780763707630133523198632828035217338564691039) (1114094121297972637944606883840000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (2228188242595945275889213767680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (2228188242595945275889213767680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-7561527415359121833865699397935799026850802187 : Int) * 1 + (0 : Int) * 2228188242595945275889213767680000000000000000) * (2228188242595945275889213767680000000000000000 : Int) = (-7561527415359121833865699397935799026850802187 : Int) * 2228188242595945275889213767680000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)))) + (0 : Rat)) = N3.frac (-7561527415359121833865699397935799026850802187) (2228188242595945275889213767680000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (1114094121297972637944606883840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (1114094121297972637944606883840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-3780763707630133523198632828035217338564691039 : Int) * 1 + (0 : Int) * 1114094121297972637944606883840000000000000000) * (1114094121297972637944606883840000000000000000 : Int) = (-3780763707630133523198632828035217338564691039 : Int) * 1114094121297972637944606883840000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)))) + (0 : Rat)) = N3.frac (-3780763707630133523198632828035217338564691039) (1114094121297972637944606883840000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (1114094121297972637944606883840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (342798191168606965521417502720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-96629763350905590125058359626873203 : Int) * 1114094121297972637944606883840000000000000000 - (-3780763707630133523198632828035217338564691039 : Int) * 730132723333839348003377567393382400) * (342798191168606965521417502720000000000000000 : Int) = (1117944120005248420428183993086259968450343637 : Int) * 730132723333839348003377567393382400 * 1114094121297972637944606883840000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.lo)))) - (((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)))) + (0 : Rat))) = N3.frac (1117944120005248420428183993086259968450343637) (342798191168606965521417502720000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (730132723333839348003377567393382400 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (2228188242595945275889213767680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (4456376485191890551778427535360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-96629763343949763020900249741863519 : Int) * 2228188242595945275889213767680000000000000000 - (-7561527415359121833865699397935799026850802187 : Int) * 730132723333839348003377567393382400) * (4456376485191890551778427535360000000000000000 : Int) = (14533273560308394039918286920005731848867619999 : Int) * 730132723333839348003377567393382400 * 2228188242595945275889213767680000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.hi)))) - (((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)))) + (0 : Rat))) = N3.frac (14533273560308394039918286920005731848867619999) (4456376485191890551778427535360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (547599542500379511002533175545036800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (273799771250189755501266587772518400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-81161395397979125772369608497089345538500301 : Int) * (273799771250189755501266587772518400000000000000 : Int) = (-81161395397979125772369608497089345538500301 : Int) * 1 * 547599542500379511002533175545036800000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo)))))) = N3.frac (-81161395397979125772369608497089345538500301) (273799771250189755501266587772518400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (182533180833459837000844391848345600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (91266590416729918500422195924172800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-27053794918263646139943692496732118087765423 : Int) * (91266590416729918500422195924172800000000000000 : Int) = (-27053794918263646139943692496732118087765423 : Int) * 1 * 182533180833459837000844391848345600000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi)))))) = N3.frac (-27053794918263646139943692496732118087765423) (91266590416729918500422195924172800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (342798191168606965521417502720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (91266590416729918500422195924172800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (2281664760418247962510554898104320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((1117944120005248420428183993086259968450343637 : Int) * 91266590416729918500422195924172800000000000000 - (-27053794918263646139943692496732118087765423 : Int) * 342798191168606965521417502720000000000000000) * (2281664760418247962510554898104320000000000000000 : Int) = (7441712407627890077523491250294564652957681383447 : Int) * 342798191168606965521417502720000000000000000 * 91266590416729918500422195924172800000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.lo)))) - (((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))))))) = N3.frac (7441712407627890077523491250294564652957681383447) (2281664760418247962510554898104320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (4456376485191890551778427535360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (273799771250189755501266587772518400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (6844994281254743887531664694312960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((14533273560308394039918286920005731848867619999 : Int) * 273799771250189755501266587772518400000000000000 - (-81161395397979125772369608497089345538500301 : Int) * 4456376485191890551778427535360000000000000000) * (6844994281254743887531664694312960000000000000000 : Int) = (22325137223518642723458797949341231353499126825989 : Int) * 4456376485191890551778427535360000000000000000 * 273799771250189755501266587772518400000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.hi)))) - (((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))))))) = N3.frac (22325137223518642723458797949341231353499126825989) (6844994281254743887531664694312960000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (2281664760418247962510554898104320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (22816647604182479625105548981043200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (2281664760418247962510554898104320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((7441712407627890077523491250294564652957681383447 : Int) * 22816647604182479625105548981043200000000000000 - (-2092488862672159861615518734751597875110375273 : Int) * 2281664760418247962510554898104320000000000000000) * (2281664760418247962510554898104320000000000000000 : Int) = (7650961293895106063685043123769724440468718910747 : Int) * 2281664760418247962510554898104320000000000000000 * 22816647604182479625105548981043200000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.lo)))) - (((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi)))))) = N3.frac (7650961293895106063685043123769724440468718910747) (2281664760418247962510554898104320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (6844994281254743887531664694312960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (22816647604182479625105548981043200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (6844994281254743887531664694312960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((22325137223518642723458797949341231353499126825989 : Int) * 22816647604182479625105548981043200000000000000 - (-2092488862855050980415664556610765741759750273 : Int) * 6844994281254743887531664694312960000000000000000) * (6844994281254743887531664694312960000000000000000 : Int) = (22952883882375158017583497316324461076027051907889 : Int) * 6844994281254743887531664694312960000000000000000 * 22816647604182479625105548981043200000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.hi)))) - (((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo)))))) = N3.frac (22952883882375158017583497316324461076027051907889) (6844994281254743887531664694312960000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (1816291269 : Int) * (274877906944 : Int) = (1816291269 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G039082FS48.d.lo) = N3.frac (1816291269) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (1816291731 : Int) * (274877906944 : Int) = (1816291731 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G039082FS48.d.hi) = N3.frac (1816291731) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (2281664760418247962510554898104320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (2281664760418247962510554898104320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((7650961293895106063685043123769724440468718910747 : Int) * 274877906944 - (1816291731 : Int) * 2281664760418247962510554898104320000000000000000) * (2281664760418247962510554898104320000000000000000 : Int) = (7635884895492137875389060000592700690468718910747 : Int) * 2281664760418247962510554898104320000000000000000 * 274877906944 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.lo)))) - (((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G039082FS48.d.hi)) = N3.frac (7635884895492137875389060000592700690468718910747) (2281664760418247962510554898104320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (6844994281254743887531664694312960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (6844994281254743887531664694312960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((22952883882375158017583497316324461076027051907889 : Int) * 274877906944 - (1816291269 : Int) * 6844994281254743887531664694312960000000000000000) * (6844994281254743887531664694312960000000000000000 : Int) = (22907654698670951640694901327229282326027051907889 : Int) * 6844994281254743887531664694312960000000000000000 * 274877906944 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.hi)))) - (((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G039082FS48.d.lo)) = N3.frac (22907654698670951640694901327229282326027051907889) (6844994281254743887531664694312960000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G039082D.lo = N3.frac (7635884895492137875389060000592700690468718910747) (2281664760418247962510554898104320000000000000000) := by simp only [q11EdgeS005G039082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G039082D.hi = N3.frac (22907654698670951640694901327229282326027051907889) (6844994281254743887531664694312960000000000000000) := by simp only [q11EdgeS005G039082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (2281664760418247962510554898104320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (2281664760418247962510554898104320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (7635884895492137875389060000592700690468718910747 : Int) * 2281664760418247962510554898104320000000000000000 = (7635884895492137875389060000592700690468718910747 : Int) * 2281664760418247962510554898104320000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.lo)))) - (((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G039082FS48.d.hi)) = q11EdgeS005G039082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (6844994281254743887531664694312960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (6844994281254743887531664694312960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (22907654698670951640694901327229282326027051907889 : Int) * 6844994281254743887531664694312960000000000000000 = (22907654698670951640694901327229282326027051907889 : Int) * 6844994281254743887531664694312960000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E2.l.hi) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E2.a.hi)))) - (((q11EdgeS005G039082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * q11EdgeS005G039082E0.l.lo) + (q11EdgeS005G039082Yp * q11EdgeS005G039082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 0 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 5 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 6 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 7 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082PE.getD 8 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 0 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 1 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 2 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 4 dflt).l.hi) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G039082Xp * (q11EdgeS005G039082FE.getD 3 dflt).l.lo) + (q11EdgeS005G039082Yp * (q11EdgeS005G039082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G039082FS48.d.lo)) = q11EdgeS005G039082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G039082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G039082C q11LiteralS005G039082S = q11EdgeS005G039082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G039082C q11LiteralS005G039082S q11EdgeS005G039082X q11EdgeS005G039082Y q11EdgeS005G039082PE q11EdgeS005G039082FE q11EdgeS005G039082E0 q11EdgeS005G039082E2 q11LiteralS005G039082FS48 q11EdgeS005G039082W
    q11EdgeS005G039082X_exact q11EdgeS005G039082Y_exact q11EdgeS005G039082PE_exact q11EdgeS005G039082FE_exact q11EdgeS005G039082E0_exact q11EdgeS005G039082E2_exact q11LiteralS005G039082FS48_exact q11EdgeS005G039082WCore_exact
theorem q11EdgeS005G039082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G039082C q11LiteralS005G039082S = (q11EdgeS005G039082W, q11EdgeS005G039082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G039082C q11LiteralS005G039082S q11EdgeS005G039082X q11EdgeS005G039082Y q11EdgeS005G039082Xp q11EdgeS005G039082Yp q11EdgeS005G039082PE q11EdgeS005G039082FE q11EdgeS005G039082E0 q11EdgeS005G039082E2 q11LiteralS005G039082FS48 q11EdgeS005G039082W q11EdgeS005G039082D
    q11EdgeS005G039082X_exact q11EdgeS005G039082Y_exact q11EdgeS005G039082Xp_exact q11EdgeS005G039082Yp_exact q11EdgeS005G039082PE_exact q11EdgeS005G039082FE_exact q11EdgeS005G039082E0_exact q11EdgeS005G039082E2_exact q11LiteralS005G039082FS48_exact q11EdgeS005G039082WCore_exact q11EdgeS005G039082DCore_exact
def q11EdgeS005G039082TAtanMagnitude : Rat := ((81483240207 : Rat) / 1000000000)
def q11EdgeS005G039082TAtanReduced : Rat := ((1000000000 : Rat) / 81483240207)
def q11EdgeS005G039082TAtanRatio : Rat := ((1000000000 : Rat) / 81483240207)
def q11EdgeS005G039082TAtanDown : Rat := ((13493715087 : Rat) / 1099511627776)
def q11EdgeS005G039082TAtanUp : Rat := ((843357193 : Rat) / 68719476736)
def q11EdgeS005G039082TAtanIndex : Nat := 0
theorem q11EdgeS005G039082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G039082T = q11EdgeS005G039082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G039082T = N3.frac (81483240207) (1000000000) := by simp only [q11LiteralS005G039082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (81483240207 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G039082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G039082TAtanMagnitude = N3.frac (81483240207) (1000000000) := by simp only [q11EdgeS005G039082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (81483240207 : Int) * 1000000000 = (81483240207 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G039082T = q11EdgeS005G039082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G039082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G039082TAtanMagnitude = q11EdgeS005G039082TAtanReduced := by
  have hBridge1 : q11EdgeS005G039082TAtanMagnitude = N3.frac (81483240207) (1000000000) := by simp only [q11EdgeS005G039082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G039082TAtanReduced = N3.frac (1000000000) (81483240207) := by simp only [q11EdgeS005G039082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 1000000000 < (81483240207 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G039082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (81483240207 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (81483240207 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1000000000 * (81483240207 : Int) = (1000000000 : Int) * 1 * (81483240207 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G039082TAtanMagnitude) = N3.frac (1000000000) (81483240207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G039082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G039082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G039082TAtanMagnitude) = N3.frac (1000000000) (81483240207) := hBridge14.trans hBridge13
  have hInt16 : (81483240207 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (81483240207 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000000000 : Int) * 81483240207 = (1000000000 : Int) * 81483240207 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G039082TAtanMagnitude) = q11EdgeS005G039082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G039082TAtanIndex_exact : atIdx q11EdgeS005G039082TAtanReduced = q11EdgeS005G039082TAtanIndex := by
  have hBridge1 : q11EdgeS005G039082TAtanReduced = N3.frac (1000000000) (81483240207) := by simp only [q11EdgeS005G039082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt26 : 0 < (81483240207 : Int) := by decide +kernel
  have hInt27 : 0 < (8 : Int) := by decide +kernel
  have hInt28 : (1000000000 : Int) * 8 < (1 : Int) * 81483240207 := by decide +kernel
  have hBridge29 : q11EdgeS005G039082TAtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt26 hInt27 hInt28
  simp only [atIdx, if_pos hBridge29, q11EdgeS005G039082TAtanIndex]
theorem q11EdgeS005G039082TAtanRatio_exact : (q11EdgeS005G039082TAtanReduced - (q11EdgeS005G039082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G039082TAtanReduced * ((q11EdgeS005G039082TAtanIndex : Rat) / 4)) = q11EdgeS005G039082TAtanRatio := by
  have hBridge1 : q11EdgeS005G039082TAtanReduced = N3.frac (1000000000) (81483240207) := by simp only [q11EdgeS005G039082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G039082TAtanRatio = N3.frac (1000000000) (81483240207) := by simp only [q11EdgeS005G039082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge5 : (q11EdgeS005G039082TAtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G039082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G039082TAtanIndex : Rat) = N3.frac (0) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G039082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (81483240207 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (81483240207 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((1000000000 : Int) * 1 - (0 : Int) * 81483240207) * (81483240207 : Int) = (1000000000 : Int) * 81483240207 * 1 := by decide +kernel
  have hBridge18 : (q11EdgeS005G039082TAtanReduced - ((q11EdgeS005G039082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (1000000000) (81483240207) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (81483240207 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 81483240207 * 1 := by decide +kernel
  have hBridge23 : (q11EdgeS005G039082TAtanReduced * ((q11EdgeS005G039082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G039082TAtanReduced * ((q11EdgeS005G039082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81483240207 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (81483240207 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1000000000 : Int) * 1 * (81483240207 : Int) = (1000000000 : Int) * 81483240207 * (1 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G039082TAtanReduced - ((q11EdgeS005G039082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082TAtanReduced * ((q11EdgeS005G039082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (1000000000) (81483240207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (81483240207 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (81483240207 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1000000000 : Int) * 81483240207 = (1000000000 : Int) * 81483240207 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G039082TAtanReduced - ((q11EdgeS005G039082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G039082TAtanReduced * ((q11EdgeS005G039082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G039082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G039082TAtanDown_exact : rdn q11EdgeS005G039082TAtanRatio = q11EdgeS005G039082TAtanDown := by
  have hBridge1 : q11EdgeS005G039082TAtanRatio = N3.frac (1000000000) (81483240207) := by simp only [q11EdgeS005G039082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (81483240207 : Nat) := by decide +kernel
  have hInt3 : (13493715087 : Int) * 81483240207 ≤ (1000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1000000000 : Int) * 1099511627776 < ((13493715087 : Int)+1) * 81483240207 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G039082TAtanRatio * (1099511627776 : Rat)⌋ = (13493715087 : Int) := N3.floor_mul (13493715087 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G039082TAtanRatio) = N3.frac (13493715087) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13493715087 : Int) * 1099511627776 = (13493715087 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G039082TAtanRatio) = q11EdgeS005G039082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G039082TAtanUp_exact : rup q11EdgeS005G039082TAtanRatio = q11EdgeS005G039082TAtanUp := by
  have hBridge1 : q11EdgeS005G039082TAtanRatio = N3.frac (1000000000) (81483240207) := by simp only [q11EdgeS005G039082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G039082TAtanRatio) = N3.frac (-1000000000) (81483240207) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (1000000000) (81483240207))
  have hInt3 : 0 < (81483240207 : Nat) := by decide +kernel
  have hInt4 : (-13493715088 : Int) * 81483240207 ≤ (-1000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-1000000000 : Int) * 1099511627776 < ((-13493715088 : Int)+1) * 81483240207 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G039082TAtanRatio) * (1099511627776 : Rat)⌋ = (-13493715088 : Int) := N3.floor_mul (-13493715088 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G039082TAtanRatio) = N3.frac (13493715088) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G039082TAtanUp = N3.frac (843357193) (68719476736) := by simp only [q11EdgeS005G039082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13493715088 : Int) * 68719476736 = (843357193 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G039082TAtanRatio) = q11EdgeS005G039082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G039082TAtanH0 : Rat := ((994116296011635692034421728765337887344520908746708792265329780647593342936800987166728457677160728008609484726485031284157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G039082TAtanH1 : Rat := ((822280702246252162676934203836342023235000758169246857764497658156404251434638529951481365211177961 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G039082TAtanH2 : Rat := ((136032589612372566174248546526859640511690012971349511500040078829428578557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G039082TAtanH3 : Rat := ((16074634979856437364867900950038296791889426741831 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G039082TAtanH4 : Rat := ((13296545292639278739009815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G039082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G039082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G039082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G039082TAtanP1 : Rat := ((182080346849131417569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G039082TAtanP2 : Rat := ((33153252708700001341892162050739441869761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G039082TAtanP3 : Rat := ((6036555752377001924093910319479800918367618196836029805231009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G039082TAtanP4 : Rat := ((1099138165166923976031869912583955296687734704951204101148312387818855643686197121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G039082TAtanP5 : Rat := ((200131458348711413603958393989471812863649461835105296204317618271656379507103667926520391953496618849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G039082TAtanP6 : Rat := ((36440005351555871770950453905226410281437354552128724118061562923150969835094142578459114594833979618914126843499855158081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G039082TAtanH6_exact : hsum (-q11EdgeS005G039082TAtanDown ^ 2) 6 0 = q11EdgeS005G039082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G039082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G039082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G039082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G039082TAtanH5_exact : hsum (-q11EdgeS005G039082TAtanDown ^ 2) 5 1 = q11EdgeS005G039082TAtanH5 := by
  have hBridge1 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13493715087 : Int) * (13493715087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082TAtanDown ^ 2) = (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) := pow_two q11EdgeS005G039082TAtanDown
  have hBridge8 : (q11EdgeS005G039082TAtanDown ^ 2) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082TAtanDown ^ 2)) = N3.frac (-182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G039082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-182080346849131417569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH6)) = q11EdgeS005G039082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G039082TAtanDown ^ 2) 5 0 q11EdgeS005G039082TAtanH6 q11EdgeS005G039082TAtanH5
    q11EdgeS005G039082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_c30970ae831ee620 : q11EdgeS005G039082TAtanH4 = N3.frac (13296545292639278739009815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082TAtanH4_exact : hsum (-q11EdgeS005G039082TAtanDown ^ 2) 4 2 = q11EdgeS005G039082TAtanH4 := by
  have hBridge1 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13493715087 : Int) * (13493715087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082TAtanDown ^ 2) = (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) := pow_two q11EdgeS005G039082TAtanDown
  have hBridge8 : (q11EdgeS005G039082TAtanDown ^ 2) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082TAtanDown ^ 2)) = N3.frac (-182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G039082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-182080346849131417569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-182080346849131417569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH5) = N3.frac (-182080346849131417569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-182080346849131417569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296545292639278739009815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH5)) = N3.frac (13296545292639278739009815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082TAtanH4 = N3.frac (13296545292639278739009815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c30970ae831ee620
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13296545292639278739009815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296545292639278739009815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH5)) = q11EdgeS005G039082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G039082TAtanDown ^ 2) 4 1 q11EdgeS005G039082TAtanH5 q11EdgeS005G039082TAtanH4
    q11EdgeS005G039082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_4dacbe7a42ec5d28 : q11EdgeS005G039082TAtanH3 = N3.frac (16074634979856437364867900950038296791889426741831) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082TAtanH3_exact : hsum (-q11EdgeS005G039082TAtanDown ^ 2) 3 3 = q11EdgeS005G039082TAtanH3 := by
  have hBridge1 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13493715087 : Int) * (13493715087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082TAtanDown ^ 2) = (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) := pow_two q11EdgeS005G039082TAtanDown
  have hBridge8 : (q11EdgeS005G039082TAtanDown ^ 2) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082TAtanDown ^ 2)) = N3.frac (-182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082TAtanH4 = N3.frac (13296545292639278739009815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c30970ae831ee620
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-182080346849131417569 : Int) * (13296545292639278739009815 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-269004397642105053233172834402346332261604415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH4) = N3.frac (-269004397642105053233172834402346332261604415) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-269004397642105053233172834402346332261604415 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074634979856437364867900950038296791889426741831 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH4)) = N3.frac (16074634979856437364867900950038296791889426741831) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082TAtanH3 = N3.frac (16074634979856437364867900950038296791889426741831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dacbe7a42ec5d28
  have hInt23 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (16074634979856437364867900950038296791889426741831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074634979856437364867900950038296791889426741831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH4)) = q11EdgeS005G039082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G039082TAtanDown ^ 2) 3 2 q11EdgeS005G039082TAtanH4 q11EdgeS005G039082TAtanH3
    q11EdgeS005G039082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_5fb90db80bd0f47f : q11EdgeS005G039082TAtanH2 = N3.frac (136032589612372566174248546526859640511690012971349511500040078829428578557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082TAtanH2_exact : hsum (-q11EdgeS005G039082TAtanDown ^ 2) 2 4 = q11EdgeS005G039082TAtanH2 := by
  have hBridge1 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13493715087 : Int) * (13493715087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082TAtanDown ^ 2) = (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) := pow_two q11EdgeS005G039082TAtanDown
  have hBridge8 : (q11EdgeS005G039082TAtanDown ^ 2) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082TAtanDown ^ 2)) = N3.frac (-182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082TAtanH3 = N3.frac (16074634979856437364867900950038296791889426741831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4dacbe7a42ec5d28
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-182080346849131417569 : Int) * (16074634979856437364867900950038296791889426741831 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2926875112605440733072206069017041405249417614629655064719734020628839 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH3) = N3.frac (-2926875112605440733072206069017041405249417614629655064719734020628839) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2926875112605440733072206069017041405249417614629655064719734020628839 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136032589612372566174248546526859640511690012971349511500040078829428578557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH3)) = N3.frac (136032589612372566174248546526859640511690012971349511500040078829428578557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082TAtanH2 = N3.frac (136032589612372566174248546526859640511690012971349511500040078829428578557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5fb90db80bd0f47f
  have hInt23 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (136032589612372566174248546526859640511690012971349511500040078829428578557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136032589612372566174248546526859640511690012971349511500040078829428578557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH3)) = q11EdgeS005G039082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G039082TAtanDown ^ 2) 2 3 q11EdgeS005G039082TAtanH3 q11EdgeS005G039082TAtanH2
    q11EdgeS005G039082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_57f3114ab4c9515c : q11EdgeS005G039082TAtanH1 = N3.frac (822280702246252162676934203836342023235000758169246857764497658156404251434638529951481365211177961) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082TAtanH1_exact : hsum (-q11EdgeS005G039082TAtanDown ^ 2) 1 5 = q11EdgeS005G039082TAtanH1 := by
  have hBridge1 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13493715087 : Int) * (13493715087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082TAtanDown ^ 2) = (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) := pow_two q11EdgeS005G039082TAtanDown
  have hBridge8 : (q11EdgeS005G039082TAtanDown ^ 2) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082TAtanDown ^ 2)) = N3.frac (-182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082TAtanH2 = N3.frac (136032589612372566174248546526859640511690012971349511500040078829428578557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5fb90db80bd0f47f
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-182080346849131417569 : Int) * (136032589612372566174248546526859640511690012971349511500040078829428578557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-24768861099406348383051012978513629013494312688152888371120285050114330302693935786346086467933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH2) = N3.frac (-24768861099406348383051012978513629013494312688152888371120285050114330302693935786346086467933) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-24768861099406348383051012978513629013494312688152888371120285050114330302693935786346086467933 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822280702246252162676934203836342023235000758169246857764497658156404251434638529951481365211177961 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH2)) = N3.frac (822280702246252162676934203836342023235000758169246857764497658156404251434638529951481365211177961) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082TAtanH1 = N3.frac (822280702246252162676934203836342023235000758169246857764497658156404251434638529951481365211177961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57f3114ab4c9515c
  have hInt23 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt24 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt25 : (822280702246252162676934203836342023235000758169246857764497658156404251434638529951481365211177961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822280702246252162676934203836342023235000758169246857764497658156404251434638529951481365211177961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH2)) = q11EdgeS005G039082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G039082TAtanDown ^ 2) 1 4 q11EdgeS005G039082TAtanH2 q11EdgeS005G039082TAtanH1
    q11EdgeS005G039082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_f0db001fb5aaa067 : q11EdgeS005G039082TAtanH0 = N3.frac (994116296011635692034421728765337887344520908746708792265329780647593342936800987166728457677160728008609484726485031284157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082TAtanH0_exact : hsum (-q11EdgeS005G039082TAtanDown ^ 2) 0 6 = q11EdgeS005G039082TAtanH0 := by
  have hBridge1 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13493715087 : Int) * (13493715087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G039082TAtanDown ^ 2) = (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) := pow_two q11EdgeS005G039082TAtanDown
  have hBridge8 : (q11EdgeS005G039082TAtanDown ^ 2) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G039082TAtanDown ^ 2)) = N3.frac (-182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G039082TAtanH1 = N3.frac (822280702246252162676934203836342023235000758169246857764497658156404251434638529951481365211177961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57f3114ab4c9515c
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-182080346849131417569 : Int) * (822280702246252162676934203836342023235000758169246857764497658156404251434638529951481365211177961 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-49907051824114983107152455821684272415821492542260174474071620555991539682872765685003335692337094213236483022753665603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH1) = N3.frac (-49907051824114983107152455821684272415821492542260174474071620555991539682872765685003335692337094213236483022753665603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-49907051824114983107152455821684272415821492542260174474071620555991539682872765685003335692337094213236483022753665603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994116296011635692034421728765337887344520908746708792265329780647593342936800987166728457677160728008609484726485031284157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH1)) = N3.frac (994116296011635692034421728765337887344520908746708792265329780647593342936800987166728457677160728008609484726485031284157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G039082TAtanH0 = N3.frac (994116296011635692034421728765337887344520908746708792265329780647593342936800987166728457677160728008609484726485031284157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f0db001fb5aaa067
  have hInt23 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (994116296011635692034421728765337887344520908746708792265329780647593342936800987166728457677160728008609484726485031284157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994116296011635692034421728765337887344520908746708792265329780647593342936800987166728457677160728008609484726485031284157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G039082TAtanDown ^ 2)) * q11EdgeS005G039082TAtanH1)) = q11EdgeS005G039082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G039082TAtanDown ^ 2) 0 5 q11EdgeS005G039082TAtanH1 q11EdgeS005G039082TAtanH0
    q11EdgeS005G039082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G039082TAtanP0_exact : (q11EdgeS005G039082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G039082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G039082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G039082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_ce5ab425d609bc80 : q11EdgeS005G039082TAtanP1 = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082TAtanP1_exact : (q11EdgeS005G039082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G039082TAtanP1 := by
  have hBridge1 : q11EdgeS005G039082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G039082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (13493715087 : Int) * (13493715087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G039082TAtanDown ^ 2) = (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) := pow_two q11EdgeS005G039082TAtanDown
  have hBridge9 : (q11EdgeS005G039082TAtanDown ^ 2) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (182080346849131417569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G039082TAtanP0 * (q11EdgeS005G039082TAtanDown ^ 2)) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G039082TAtanP1 = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce5ab425d609bc80
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182080346849131417569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (182080346849131417569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082TAtanP0 * (q11EdgeS005G039082TAtanDown ^ 2)) = q11EdgeS005G039082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082TAtanDown ^ 2) 0 q11EdgeS005G039082TAtanP0 q11EdgeS005G039082TAtanP1 q11EdgeS005G039082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_232c61c5b5b09a39 : q11EdgeS005G039082TAtanP2 = N3.frac (33153252708700001341892162050739441869761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082TAtanP2_exact : (q11EdgeS005G039082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G039082TAtanP2 := by
  have hBridge1 : q11EdgeS005G039082TAtanP1 = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce5ab425d609bc80
  have hBridge2 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (13493715087 : Int) * (13493715087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G039082TAtanDown ^ 2) = (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) := pow_two q11EdgeS005G039082TAtanDown
  have hBridge9 : (q11EdgeS005G039082TAtanDown ^ 2) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (182080346849131417569 : Int) * (182080346849131417569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33153252708700001341892162050739441869761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G039082TAtanP1 * (q11EdgeS005G039082TAtanDown ^ 2)) = N3.frac (33153252708700001341892162050739441869761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G039082TAtanP2 = N3.frac (33153252708700001341892162050739441869761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_232c61c5b5b09a39
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33153252708700001341892162050739441869761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33153252708700001341892162050739441869761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082TAtanP1 * (q11EdgeS005G039082TAtanDown ^ 2)) = q11EdgeS005G039082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082TAtanDown ^ 2) 1 q11EdgeS005G039082TAtanP1 q11EdgeS005G039082TAtanP2 q11EdgeS005G039082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_9ee5e6a468f6e161 : q11EdgeS005G039082TAtanP3 = N3.frac (6036555752377001924093910319479800918367618196836029805231009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082TAtanP3_exact : (q11EdgeS005G039082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G039082TAtanP3 := by
  have hBridge1 : q11EdgeS005G039082TAtanP2 = N3.frac (33153252708700001341892162050739441869761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_232c61c5b5b09a39
  have hBridge2 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (13493715087 : Int) * (13493715087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G039082TAtanDown ^ 2) = (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) := pow_two q11EdgeS005G039082TAtanDown
  have hBridge9 : (q11EdgeS005G039082TAtanDown ^ 2) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (33153252708700001341892162050739441869761 : Int) * (182080346849131417569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6036555752377001924093910319479800918367618196836029805231009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G039082TAtanP2 * (q11EdgeS005G039082TAtanDown ^ 2)) = N3.frac (6036555752377001924093910319479800918367618196836029805231009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G039082TAtanP3 = N3.frac (6036555752377001924093910319479800918367618196836029805231009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ee5e6a468f6e161
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6036555752377001924093910319479800918367618196836029805231009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6036555752377001924093910319479800918367618196836029805231009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082TAtanP2 * (q11EdgeS005G039082TAtanDown ^ 2)) = q11EdgeS005G039082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082TAtanDown ^ 2) 2 q11EdgeS005G039082TAtanP2 q11EdgeS005G039082TAtanP3 q11EdgeS005G039082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_942136cec3d8253a : q11EdgeS005G039082TAtanP4 = N3.frac (1099138165166923976031869912583955296687734704951204101148312387818855643686197121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082TAtanP4_exact : (q11EdgeS005G039082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G039082TAtanP4 := by
  have hBridge1 : q11EdgeS005G039082TAtanP3 = N3.frac (6036555752377001924093910319479800918367618196836029805231009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ee5e6a468f6e161
  have hBridge2 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (13493715087 : Int) * (13493715087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G039082TAtanDown ^ 2) = (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) := pow_two q11EdgeS005G039082TAtanDown
  have hBridge9 : (q11EdgeS005G039082TAtanDown ^ 2) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (6036555752377001924093910319479800918367618196836029805231009 : Int) * (182080346849131417569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1099138165166923976031869912583955296687734704951204101148312387818855643686197121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G039082TAtanP3 * (q11EdgeS005G039082TAtanDown ^ 2)) = N3.frac (1099138165166923976031869912583955296687734704951204101148312387818855643686197121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G039082TAtanP4 = N3.frac (1099138165166923976031869912583955296687734704951204101148312387818855643686197121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_942136cec3d8253a
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1099138165166923976031869912583955296687734704951204101148312387818855643686197121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1099138165166923976031869912583955296687734704951204101148312387818855643686197121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082TAtanP3 * (q11EdgeS005G039082TAtanDown ^ 2)) = q11EdgeS005G039082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082TAtanDown ^ 2) 3 q11EdgeS005G039082TAtanP3 q11EdgeS005G039082TAtanP4 q11EdgeS005G039082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_745bcb5b16ebaff4 : q11EdgeS005G039082TAtanP5 = N3.frac (200131458348711413603958393989471812863649461835105296204317618271656379507103667926520391953496618849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082TAtanP5_exact : (q11EdgeS005G039082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G039082TAtanP5 := by
  have hBridge1 : q11EdgeS005G039082TAtanP4 = N3.frac (1099138165166923976031869912583955296687734704951204101148312387818855643686197121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_942136cec3d8253a
  have hBridge2 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (13493715087 : Int) * (13493715087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G039082TAtanDown ^ 2) = (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) := pow_two q11EdgeS005G039082TAtanDown
  have hBridge9 : (q11EdgeS005G039082TAtanDown ^ 2) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1099138165166923976031869912583955296687734704951204101148312387818855643686197121 : Int) * (182080346849131417569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (200131458348711413603958393989471812863649461835105296204317618271656379507103667926520391953496618849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G039082TAtanP4 * (q11EdgeS005G039082TAtanDown ^ 2)) = N3.frac (200131458348711413603958393989471812863649461835105296204317618271656379507103667926520391953496618849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G039082TAtanP5 = N3.frac (200131458348711413603958393989471812863649461835105296204317618271656379507103667926520391953496618849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_745bcb5b16ebaff4
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200131458348711413603958393989471812863649461835105296204317618271656379507103667926520391953496618849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (200131458348711413603958393989471812863649461835105296204317618271656379507103667926520391953496618849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082TAtanP4 * (q11EdgeS005G039082TAtanDown ^ 2)) = q11EdgeS005G039082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082TAtanDown ^ 2) 4 q11EdgeS005G039082TAtanP4 q11EdgeS005G039082TAtanP5 q11EdgeS005G039082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_f36f3f3361901dc3 : q11EdgeS005G039082TAtanP6 = N3.frac (36440005351555871770950453905226410281437354552128724118061562923150969835094142578459114594833979618914126843499855158081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082TAtanP6_exact : (q11EdgeS005G039082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G039082TAtanP6 := by
  have hBridge1 : q11EdgeS005G039082TAtanP5 = N3.frac (200131458348711413603958393989471812863649461835105296204317618271656379507103667926520391953496618849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_745bcb5b16ebaff4
  have hBridge2 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (13493715087 : Int) * (13493715087 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (182080346849131417569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G039082TAtanDown ^ 2) = (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanDown) := pow_two q11EdgeS005G039082TAtanDown
  have hBridge9 : (q11EdgeS005G039082TAtanDown ^ 2) = N3.frac (182080346849131417569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (200131458348711413603958393989471812863649461835105296204317618271656379507103667926520391953496618849 : Int) * (182080346849131417569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (36440005351555871770950453905226410281437354552128724118061562923150969835094142578459114594833979618914126843499855158081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G039082TAtanP5 * (q11EdgeS005G039082TAtanDown ^ 2)) = N3.frac (36440005351555871770950453905226410281437354552128724118061562923150969835094142578459114594833979618914126843499855158081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G039082TAtanP6 = N3.frac (36440005351555871770950453905226410281437354552128724118061562923150969835094142578459114594833979618914126843499855158081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f36f3f3361901dc3
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36440005351555871770950453905226410281437354552128724118061562923150969835094142578459114594833979618914126843499855158081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (36440005351555871770950453905226410281437354552128724118061562923150969835094142578459114594833979618914126843499855158081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G039082TAtanP5 * (q11EdgeS005G039082TAtanDown ^ 2)) = q11EdgeS005G039082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G039082TAtanDown ^ 2) 5 q11EdgeS005G039082TAtanP5 q11EdgeS005G039082TAtanP6 q11EdgeS005G039082TAtanP5_exact hBridge19
def q11EdgeS005G039082TAtanSeries : QI := ⟨((210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697 : Rat) / (5005 * 2 ^ 520)), ((210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G039082TAtanShifted : QI := ⟨((210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697 : Rat) / (5005 * 2 ^ 520)), ((210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G039082TAtanPositive : QI := ⟨((510676105601406162909808291142858683788238104490844756494399568575138601941174923444171239481316895788983586168789791831490531179876708595858353368706500324378724483766656173 : Rat) / (95462799072265625 * 2 ^ 520)), ((510676105601704173766059582426617946537614102553449084134607164881464829260837828374398028200893807717478064634007667618438765816522347241794185716677870663443796210164982611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G039082TAtanValue : QI := ⟨((856807894237 : Rat) / 549755813888), ((428403947119 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a4d1d423fb51a296 : q11EdgeS005G039082TAtanSeries.lo = N3.frac (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_42db42be2aed12eb : q11EdgeS005G039082TAtanSeries.hi = N3.frac (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G039082TAtanSeries_exact : atser q11EdgeS005G039082TAtanRatio = q11EdgeS005G039082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G039082TAtanRatio q11EdgeS005G039082TAtanDown q11EdgeS005G039082TAtanUp q11EdgeS005G039082TAtanH0 q11EdgeS005G039082TAtanP6 q11EdgeS005G039082TAtanSeries
    q11EdgeS005G039082TAtanDown_exact q11EdgeS005G039082TAtanUp_exact q11EdgeS005G039082TAtanH0_exact q11EdgeS005G039082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G039082TAtanSeries.lo = N3.frac (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4d1d423fb51a296
      have hBridge3 : q11EdgeS005G039082TAtanSeries.hi = N3.frac (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42db42be2aed12eb
      have hBridge4 : q11EdgeS005G039082TAtanDown = N3.frac (13493715087) (1099511627776) := by simp only [q11EdgeS005G039082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G039082TAtanUp = N3.frac (843357193) (68719476736) := by simp only [q11EdgeS005G039082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G039082TAtanH0 = N3.frac (994116296011635692034421728765337887344520908746708792265329780647593342936800987166728457677160728008609484726485031284157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f0db001fb5aaa067
      have hBridge7 : q11EdgeS005G039082TAtanP6 = N3.frac (36440005351555871770950453905226410281437354552128724118061562923150969835094142578459114594833979618914126843499855158081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f36f3f3361901dc3
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (13493715087 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G039082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt15 : (13493715087 : Int) * (994116296011635692034421728765337887344520908746708792265329780647593342936800987166728457677160728008609484726485031284157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (13414322061724766465152562204761461733113468153142414691786229368154830921827076368048177173790544690853677269945067135118696294976659 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanH0) = N3.frac (13414322061724766465152562204761461733113468153142414691786229368154830921827076368048177173790544690853677269945067135118696294976659) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (13493715087 : Int) * (36440005351555871770950453905226410281437354552128724118061562923150969835094142578459114594833979618914126843499855158081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (491711049982650205839111548190451680565483147165427492597948080810922063242491733776282835820973163043992063945565683428912359668047 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanP6) = N3.frac (491711049982650205839111548190451680565483147165427492597948080810922063242491733776282835820973163043992063945565683428912359668047) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (491711049982650205839111548190451680565483147165427492597948080810922063242491733776282835820973163043992063945565683428912359668047 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (491711049982650205839111548190451680565483147165427492597948080810922063242491733776282835820973163043992063945565683428912359668047 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (491711049982650205839111548190451680565483147165427492597948080810922063242491733776282835820973163043992063945565683428912359668047) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt35 : ((13414322061724766465152562204761461733113468153142414691786229368154830921827076368048177173790544690853677269945067135118696294976659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (491711049982650205839111548190451680565483147165427492597948080810922063242491733776282835820973163043992063945565683428912359668047 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanH0) - ((q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt40 : ((13414322061724766465152562204761461733113468153142414691786229368154830921827076368048177173790544690853677269945067135118696294976659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (491711049982650205839111548190451680565483147165427492597948080810922063242491733776282835820973163043992063945565683428912359668047 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (210819963809587802143617693025212470127259428022886499628762652892241191592911766050465981681405134759919735155348613039664942984337238444074774819522813095887 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanH0) + ((q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (210819963809587802143617693025212470127259428022886499628762652892241191592911766050465981681405134759919735155348613039664942984337238444074774819522813095887) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((843357193 : Int) * 1099511627776 - (13493715087 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G039082TAtanUp - q11EdgeS005G039082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt50 : ((210819963809587802143617693025212470127259428022886499628762652892241191592911766050465981681405134759919735155348613039664942984337238444074774819522813095887 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanH0) + ((q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G039082TAtanUp - q11EdgeS005G039082TAtanDown)) = N3.frac (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt54 : (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanH0) - ((q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G039082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt58 : (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanH0) + ((q11EdgeS005G039082TAtanDown * q11EdgeS005G039082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G039082TAtanUp - q11EdgeS005G039082TAtanDown)) = q11EdgeS005G039082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_c10cd3f68bdf42ea : q11EdgeS005G039082TAtanShifted.lo = N3.frac (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_d7c2490ca2c158a7 : q11EdgeS005G039082TAtanShifted.hi = N3.frac (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G039082TAtanShifted_exact : atanS q11EdgeS005G039082TAtanReduced = q11EdgeS005G039082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G039082TAtanReduced q11EdgeS005G039082TAtanRatio q11EdgeS005G039082TAtanIndex q11EdgeS005G039082TAtanSeries q11EdgeS005G039082TAtanShifted
    q11EdgeS005G039082TAtanIndex_exact q11EdgeS005G039082TAtanRatio_exact q11EdgeS005G039082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G039082TAtanShifted.lo = N3.frac (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c10cd3f68bdf42ea
      have hBridge3 : q11EdgeS005G039082TAtanShifted.hi = N3.frac (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7c2490ca2c158a7
      have hBridge4 : q11EdgeS005G039082TAtanSeries.lo = N3.frac (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4d1d423fb51a296
      have hBridge5 : q11EdgeS005G039082TAtanSeries.hi = N3.frac (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42db42be2aed12eb
      have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge10 : ((0 : Rat) + q11EdgeS005G039082TAtanSeries.lo) = N3.frac (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge15 : ((0 : Rat) + q11EdgeS005G039082TAtanSeries.hi) = N3.frac (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt17 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt18 : (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge19 : ((0 : Rat) + q11EdgeS005G039082TAtanSeries.lo) = q11EdgeS005G039082TAtanShifted.lo := by simpa only [hBridge10, hBridge2] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt21 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt22 : (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge23 : ((0 : Rat) + q11EdgeS005G039082TAtanSeries.hi) = q11EdgeS005G039082TAtanShifted.hi := by simpa only [hBridge15, hBridge3] using N3.eq hInt20 hInt21 hInt22
      simp only [q11QIFields082, q11EdgeS005G039082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge19, hBridge23⟩)
private theorem root158SharedFracBridge_263c21693aadfcef : q11EdgeS005G039082TAtanPositive.lo = N3.frac (510676105601406162909808291142858683788238104490844756494399568575138601941174923444171239481316895788983586168789791831490531179876708595858353368706500324378724483766656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6593c1556124f9c : q11EdgeS005G039082TAtanPositive.hi = N3.frac (510676105601704173766059582426617946537614102553449084134607164881464829260837828374398028200893807717478064634007667618438765816522347241794185716677870663443796210164982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G039082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G039082TAtanPositive_exact : atanP q11EdgeS005G039082TAtanMagnitude = q11EdgeS005G039082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G039082TAtanMagnitude q11EdgeS005G039082TAtanReduced q11EdgeS005G039082TAtanShifted q11EdgeS005G039082TAtanPositive q11EdgeS005G039082TAtanReduced_exact q11EdgeS005G039082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G039082TAtanMagnitude = N3.frac (81483240207) (1000000000) := by simp only [q11EdgeS005G039082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082TAtanShifted.lo = N3.frac (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c10cd3f68bdf42ea
  have hBridge3 : q11EdgeS005G039082TAtanShifted.hi = N3.frac (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7c2490ca2c158a7
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1000000000 < (81483240207 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G039082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (210819963825212153637949234143277364262374225383158233332800833502291272175836751603258908610107266805752512471003546829927583131928955562349612687480795426767 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510676105601406162909808291142858683788238104490844756494399568575138601941174923444171239481316895788983586168789791831490531179876708595858353368706500324378724483766656173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082TAtanShifted.hi) = N3.frac (510676105601406162909808291142858683788238104490844756494399568575138601941174923444171239481316895788983586168789791831490531179876708595858353368706500324378724483766656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (210819963809587802143617314407703983486600931906994392980968617470217874213742465630443757271416438041284727417565030890329399110448000358498534557005868699697 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510676105601704173766059582426617946537614102553449084134607164881464829260837828374398028200893807717478064634007667618438765816522347241794185716677870663443796210164982611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082TAtanShifted.lo) = N3.frac (510676105601704173766059582426617946537614102553449084134607164881464829260837828374398028200893807717478064634007667618438765816522347241794185716677870663443796210164982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G039082TAtanPositive.lo = N3.frac (510676105601406162909808291142858683788238104490844756494399568575138601941174923444171239481316895788983586168789791831490531179876708595858353368706500324378724483766656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_263c21693aadfcef
  have hBridge46 : q11EdgeS005G039082TAtanPositive.hi = N3.frac (510676105601704173766059582426617946537614102553449084134607164881464829260837828374398028200893807717478064634007667618438765816522347241794185716677870663443796210164982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6593c1556124f9c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (510676105601406162909808291142858683788238104490844756494399568575138601941174923444171239481316895788983586168789791831490531179876708595858353368706500324378724483766656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510676105601406162909808291142858683788238104490844756494399568575138601941174923444171239481316895788983586168789791831490531179876708595858353368706500324378724483766656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G039082TAtanShifted.hi) = q11EdgeS005G039082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (510676105601704173766059582426617946537614102553449084134607164881464829260837828374398028200893807717478064634007667618438765816522347241794185716677870663443796210164982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510676105601704173766059582426617946537614102553449084134607164881464829260837828374398028200893807717478064634007667618438765816522347241794185716677870663443796210164982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G039082TAtanShifted.lo) = q11EdgeS005G039082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G039082TAtanValue_exact : atanI q11LiteralS005G039082T = q11EdgeS005G039082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G039082T q11EdgeS005G039082TAtanMagnitude q11EdgeS005G039082TAtanPositive q11EdgeS005G039082TAtanValue q11EdgeS005G039082TAtanMagnitude_exact q11EdgeS005G039082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G039082T = N3.frac (81483240207) (1000000000) := by simp only [q11LiteralS005G039082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G039082TAtanPositive.lo = N3.frac (510676105601406162909808291142858683788238104490844756494399568575138601941174923444171239481316895788983586168789791831490531179876708595858353368706500324378724483766656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_263c21693aadfcef
  have hBridge3 : q11EdgeS005G039082TAtanPositive.hi = N3.frac (510676105601704173766059582426617946537614102553449084134607164881464829260837828374398028200893807717478064634007667618438765816522347241794185716677870663443796210164982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6593c1556124f9c
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (81483240207 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G039082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt10 : (1713615788474 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (510676105601406162909808291142858683788238104490844756494399568575138601941174923444171239481316895788983586168789791831490531179876708595858353368706500324378724483766656173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23896194871341271778645069162026391867315095384913276850459361078916562112351165501299443046486466983452693800790508372923711911780834117372995010135750648901416527748661248 rfl
  have hInt11 : (510676105601406162909808291142858683788238104490844756494399568575138601941174923444171239481316895788983586168789791831490531179876708595858353368706500324378724483766656173 : Int) * 1099511627776 < ((1713615788474 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 303770204979062529409675219490416283269570773423997508576818104867506430907756757442515893195336539147351063280378254735098935468462293727265190601560786951098583472251338751 rfl
  have hBridge12 : (rdn q11EdgeS005G039082TAtanPositive.lo) = N3.frac (1713615788474) 1099511627776 := root129_rdn_cert (1713615788474 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt14 : ((1713615788476 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (510676105601704173766059582426617946537614102553449084134607164881464829260837828374398028200893807717478064634007667618438765816522347241794185716677870663443796210164982611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23896196672714295298392478593668474809135864082685572752217221856055660530635412460729339331018795172533741720052186052731112615537258036172262349201268927319828135344603135 rfl
  have hInt15 : (510676105601704173766059582426617946537614102553449084134607164881464829260837828374398028200893807717478064634007667618438765816522347241794185716677870663443796210164982611 : Int) * 1099511627776 ≤ (1713615788476 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 303770203177689505889927810058774200327750004726225212675060244090367332489472510483085996910804210958270015361116577055291534764705869808465923262495268672680171864655396864 rfl
  have hBridge16 : (rup q11EdgeS005G039082TAtanPositive.hi) = N3.frac (1713615788476) 1099511627776 := root129_rup_cert (1713615788476 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G039082TAtanValue.lo = N3.frac (856807894237) (549755813888) := by simp only [q11EdgeS005G039082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G039082TAtanValue.hi = N3.frac (428403947119) (274877906944) := by simp only [q11EdgeS005G039082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1713615788474 : Int) * 549755813888 = (856807894237 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G039082TAtanPositive.lo) = q11EdgeS005G039082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1713615788476 : Int) * 274877906944 = (428403947119 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G039082TAtanPositive.hi) = q11EdgeS005G039082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G039082T : QI := ⟨((856807894237 : Rat) / 274877906944), ((428403947119 : Rat) / 137438953472)⟩
theorem q11EdgeS005G039082T_exact : smul 2 (atanI q11LiteralS005G039082T) = q11EdgeS005G039082T := by
  exact q11TFromAtan082_exact q11LiteralS005G039082T q11EdgeS005G039082TAtanValue q11EdgeS005G039082T q11EdgeS005G039082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G039082TAtanValue.lo = N3.frac (856807894237) (549755813888) := by simp only [q11EdgeS005G039082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G039082TAtanValue.hi = N3.frac (428403947119) (274877906944) := by simp only [q11EdgeS005G039082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G039082T.lo = N3.frac (856807894237) (274877906944) := by simp only [q11EdgeS005G039082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G039082T.hi = N3.frac (428403947119) (137438953472) := by simp only [q11EdgeS005G039082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (856807894237 : Int) * (274877906944 : Int) = (856807894237 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G039082TAtanValue.lo) = N3.frac (856807894237) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (856807894237 : Int) * 274877906944 = (856807894237 : Int) * 274877906944 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G039082TAtanValue.lo) = q11EdgeS005G039082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (428403947119 : Int) * (137438953472 : Int) = (428403947119 : Int) * 1 * 274877906944 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G039082TAtanValue.hi) = N3.frac (428403947119) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (428403947119 : Int) * 137438953472 = (428403947119 : Int) * 137438953472 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G039082TAtanValue.hi) = q11EdgeS005G039082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
