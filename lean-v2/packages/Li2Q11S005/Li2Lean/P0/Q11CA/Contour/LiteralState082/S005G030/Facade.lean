/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G030.Edges08_08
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

def q11EdgeS005G030082PE : List EV := [q11EdgeS005G030082P00, q11EdgeS005G030082P01, q11EdgeS005G030082P02, q11EdgeS005G030082P03, q11EdgeS005G030082P04, q11EdgeS005G030082P05, q11EdgeS005G030082P06, q11EdgeS005G030082P07, q11EdgeS005G030082P08]
def q11EdgeS005G030082FE : List EV := [q11EdgeS005G030082F00, q11EdgeS005G030082F01, q11EdgeS005G030082F02, q11EdgeS005G030082F03, q11EdgeS005G030082F04]
theorem q11EdgeS005G030082PE_exact : q11PEdges q11EdgeS005G030082X q11EdgeS005G030082Y = q11EdgeS005G030082PE := by
  change [edge (q11EdgeS005G030082X - pinnedEdge 0) q11EdgeS005G030082Y, edge (q11EdgeS005G030082X - pinnedEdge 1) q11EdgeS005G030082Y, edge (q11EdgeS005G030082X - pinnedEdge 2) q11EdgeS005G030082Y, edge (q11EdgeS005G030082X - pinnedEdge 3) q11EdgeS005G030082Y, edge (q11EdgeS005G030082X - pinnedEdge 4) q11EdgeS005G030082Y, edge (q11EdgeS005G030082X - pinnedEdge 5) q11EdgeS005G030082Y, edge (q11EdgeS005G030082X - pinnedEdge 6) q11EdgeS005G030082Y, edge (q11EdgeS005G030082X - pinnedEdge 7) q11EdgeS005G030082Y, edge (q11EdgeS005G030082X - pinnedEdge 8) q11EdgeS005G030082Y] = q11EdgeS005G030082PE
  rw [q11EdgeS005G030082P00_exact, q11EdgeS005G030082P01_exact, q11EdgeS005G030082P02_exact, q11EdgeS005G030082P03_exact, q11EdgeS005G030082P04_exact, q11EdgeS005G030082P05_exact, q11EdgeS005G030082P06_exact, q11EdgeS005G030082P07_exact, q11EdgeS005G030082P08_exact]
  rfl
theorem q11EdgeS005G030082FE_exact : q11FEdges q11EdgeS005G030082X q11EdgeS005G030082Y = q11EdgeS005G030082FE := by
  change [edge (q11EdgeS005G030082X + frequencyEdge 0) q11EdgeS005G030082Y, edge (q11EdgeS005G030082X + frequencyEdge 1) q11EdgeS005G030082Y, edge (q11EdgeS005G030082X + frequencyEdge 2) q11EdgeS005G030082Y, edge (q11EdgeS005G030082X + frequencyEdge 3) q11EdgeS005G030082Y, edge (q11EdgeS005G030082X + frequencyEdge 4) q11EdgeS005G030082Y] = q11EdgeS005G030082FE
  rw [q11EdgeS005G030082F00_exact, q11EdgeS005G030082F01_exact, q11EdgeS005G030082F02_exact, q11EdgeS005G030082F03_exact, q11EdgeS005G030082F04_exact]
  rfl
def q11EdgeS005G030082W : QI := ⟨((-622743368450532385617965106279464008628856985287567 : Rat) / 392814474444952822737797120000000000000000000000000), ((-14945840823725161215408815492504408671211382845012807 : Rat) / 9427547386678867745707130880000000000000000000000000)⟩
def q11EdgeS005G030082D : QI := ⟨((22384758006870155521061388607669499038677266321 : Rat) / 9653808523959160571604102021120000000000000000), ((7461586016607774258545183236305545197953799953 : Rat) / 3217936174653053523868034007040000000000000000)⟩
theorem q11EdgeS005G030082WCore_exact : q11WIcore q11EdgeS005G030082X q11EdgeS005G030082PE q11EdgeS005G030082FE q11EdgeS005G030082E0 q11EdgeS005G030082E2 q11LiteralS005G030082FS48 = q11EdgeS005G030082W := by
  exact q11WICore082_exact q11EdgeS005G030082X q11EdgeS005G030082PE q11EdgeS005G030082FE q11EdgeS005G030082E0 q11EdgeS005G030082E2 q11LiteralS005G030082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G030082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G030082X = (Li2Lean.P0.Q11Data.N3.frac (-320967795230860351039) (23413567211923171445000)) := by unfold q11EdgeS005G030082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G030082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (180727044731) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (90363522587) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G030082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (248681960845) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (248681960847) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G030082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (300744264223) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (150372132113) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G030082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (336204255875) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (168102128383) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G030082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (355396111789) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (355396111791) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G030082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (89783267881) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (179566535763) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G030082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (348396112015) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (43549514003) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G030082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (324181539239) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (162090769623) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G030082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (287433510071) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (287433510075) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G030082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-72685723885) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-145371447769) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G030082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-193621840113) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-193621840109) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G030082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (146766803771) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (293533607545) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G030082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (28145862989) (17179869184)), (Li2Lean.P0.Q11Data.N3.frac (1801335231319) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G030082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3328146369031) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (416018296131) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G030082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10006057551) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (10006057553) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G030082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-38315449151) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-19157724575) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G030082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-335538034305) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-335538034223) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G030082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((180727044731 : Int) * (1099511627776) - (287433510075) * (1099511627776)) * (17179869184) = (-1667288521) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (180727044731) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (287433510075) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1667288521) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((90363522587 : Int) * (1099511627776) - (287433510071) * (549755813888)) * (1099511627776) = (-106706464897) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (90363522587) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (287433510071) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-106706464897) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1667288521) (17179869184)), (Li2Lean.P0.Q11Data.N3.frac (-106706464897) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((10006057551 : Int) * (137438953472) - (-19157724575) * (1099511627776)) * (1099511627776) = (163267854151) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (10006057551) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-19157724575) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (163267854151) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((10006057553 : Int) * (274877906944) - (-38315449151) * (1099511627776)) * (1099511627776) = (163267854157) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (10006057553) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-38315449151) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (163267854157) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082E0.g q11EdgeS005G030082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (163267854151) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (163267854157) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-1667288521 : Int) * (1099511627776) + (163267854151) * (17179869184)) * (1099511627776) = (56561388807) * (17179869184) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-1667288521) (17179869184)) + (Li2Lean.P0.Q11Data.N3.frac (163267854151) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (56561388807) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-106706464897 : Int) * (1099511627776) + (163267854157) * (1099511627776)) * (274877906944) = (14140347315) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-106706464897) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (163267854157) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14140347315) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082E0.g q11EdgeS005G030082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (56561388807) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (14140347315) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (1534431540800596963819520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((-320967795230860351039 : Int) * (157148464642155793327314923)) * (1534431540800596963819520000000000000000000000000) = (-50439596220107558743271950071176241951083254997) * (23413567211923171445000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (-320967795230860351039) (23413567211923171445000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-50439596220107558743271950071176241951083254997) (1534431540800596963819520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (12275452326404775710556160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((-320967795230860351039 : Int) * (1257187716482548928405104471)) * (12275452326404775710556160000000000000000000000000) = (-403516769550723683078879300730607141574528395369) * (23413567211923171445000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (-320967795230860351039) (23413567211923171445000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-403516769550723683078879300730607141574528395369) (12275452326404775710556160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (23413567211923171445000) := by decide +kernel
      have hN3W0077 : (-320967795230860351039 : Int) * 1 < (0 : Int) * (23413567211923171445000) := by decide +kernel
      have hN3W0078 : (Li2Lean.P0.Q11Data.N3.frac (-320967795230860351039) (23413567211923171445000)) < (0 : Rat) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.lt hN3W0076 hN3W0075 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G030082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-50439596220107558743271950071176241951083254997) (1534431540800596963819520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-403516769550723683078879300730607141574528395369) (12275452326404775710556160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_neg (not_le_of_gt hN3W0078)]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-72685723885 : Int) * (1099511627776) - (10006057553) * (274877906944)) * (1099511627776) = (-300748953093) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-72685723885) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (10006057553) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-300748953093) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-145371447769 : Int) * (1099511627776) - (10006057551) * (549755813888)) * (1099511627776) = (-300748953089) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-145371447769) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (10006057551) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-300748953089) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F00.g q11EdgeS005G030082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-300748953093) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-300748953089) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (1534431540800596963819520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (767215770400298481909760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((-50439596220107558743271950071176241951083254997 : Int) * (1099511627776) + (-300748953093) * (1534431540800596963819520000000000000000000000000)) * (767215770400298481909760000000000000000000000000) = (-235076005098104856476207497193525409259843385311) * (1534431540800596963819520000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (-50439596220107558743271950071176241951083254997) (1534431540800596963819520000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-300748953093) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-235076005098104856476207497193525409259843385311) (767215770400298481909760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (12275452326404775710556160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (12275452326404775710556160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((-403516769550723683078879300730607141574528395369 : Int) * (1099511627776) + (-300748953089) * (12275452326404775710556160000000000000000000000000)) * (12275452326404775710556160000000000000000000000000) = (-3761216081314883081341098416753193964084294020369) * (12275452326404775710556160000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (-403516769550723683078879300730607141574528395369) (12275452326404775710556160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-300748953089) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-3761216081314883081341098416753193964084294020369) (12275452326404775710556160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G030082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F00.g q11EdgeS005G030082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-235076005098104856476207497193525409259843385311) (767215770400298481909760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3761216081314883081341098416753193964084294020369) (12275452326404775710556160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (767215770400298481909760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (767215770400298481909760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((-235076005098104856476207497193525409259843385311 : Int) * (2000000000000000000000) + (1693147180559945309417) * (767215770400298481909760000000000000000000000000)) * (767215770400298481909760000000000000000000000000) = (414428604169091002398886663745932560876261574689) * (767215770400298481909760000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (-235076005098104856476207497193525409259843385311) (767215770400298481909760000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (414428604169091002398886663745932560876261574689) (767215770400298481909760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (12275452326404775710556160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (12275452326404775710556160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((-3761216081314883081341098416753193964084294020369 : Int) * (1000000000000000000000) + (846573590279972654709) * (12275452326404775710556160000000000000000000000000)) * (12275452326404775710556160000000000000000000000000) = (6630857666960250660666545884441335945948663419631) * (12275452326404775710556160000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (-3761216081314883081341098416753193964084294020369) (12275452326404775710556160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6630857666960250660666545884441335945948663419631) (12275452326404775710556160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G030082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F00.g q11EdgeS005G030082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (414428604169091002398886663745932560876261574689) (767215770400298481909760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (6630857666960250660666545884441335945948663419631) (12275452326404775710556160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0169 : ((180727044731 : Int) * (1099511627776) - (248681960847) * (1099511627776)) * (274877906944) = (-16988729029) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (180727044731) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (248681960847) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-16988729029) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((90363522587 : Int) * (1099511627776) - (248681960845) * (549755813888)) * (1099511627776) = (-67954915671) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (90363522587) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (248681960845) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-67954915671) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-16988729029) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-67954915671) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-16988729029)) * (25769803776000000000000) = (-118921103203) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-16988729029) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-118921103203) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-67954915671)) * (34359738368000000000000) = (-158561469899) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-67954915671) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-158561469899) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-118921103203) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-158561469899) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0218 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((248681960845 : Int) * (549755813888) - (150372132113) * (1099511627776)) * (1099511627776) = (-52062303381) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (248681960845) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (150372132113) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-52062303381) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((248681960847 : Int) * (1099511627776) - (300744264223) * (1099511627776)) * (68719476736) = (-3253893961) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (248681960847) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (300744264223) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-3253893961) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-52062303381) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-3253893961) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-52062303381)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-52062303381) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-3253893961)) * (1) = (0) * (1) * (68719476736) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-3253893961) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0270 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((300744264223 : Int) * (549755813888) - (168102128383) * (1099511627776)) * (1099511627776) = (-35459992543) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (300744264223) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (168102128383) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-35459992543) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((150372132113 : Int) * (1099511627776) - (336204255875) * (549755813888)) * (1099511627776) = (-35459991649) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (150372132113) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (336204255875) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-35459991649) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-35459992543) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-35459991649) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-35459992543)) * (16492674416640000000000) = (-152765415605831671379) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-35459992543) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-152765415605831671379) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-35459991649)) * (16492674416640000000000) = (-152765411754384681197) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-35459991649) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-152765411754384681197) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-152765415605831671379) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (-152765411754384681197) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((336204255875 : Int) * (1099511627776) - (355396111791) * (1099511627776)) * (274877906944) = (-4797963979) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (336204255875) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (355396111791) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4797963979) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((168102128383 : Int) * (1099511627776) - (355396111789) * (549755813888)) * (1099511627776) = (-19191855023) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (168102128383) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (355396111789) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-19191855023) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4797963979) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-19191855023) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-4797963979)) * (103079215104000000000000) = (-992886513315577130891) * (375000000000) * (274877906944) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-4797963979) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-992886513315577130891) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-19191855023)) * (412316860416000000000000) = (-3971545868465661389167) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-19191855023) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-3971545868465661389167) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-992886513315577130891) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3971545868465661389167) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((355396111789 : Int) * (549755813888) - (179566535763) * (1099511627776)) * (1099511627776) = (-3736959737) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (355396111789) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (179566535763) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-3736959737) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((355396111791 : Int) * (274877906944) - (89783267881) * (1099511627776)) * (1099511627776) = (-3736959733) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (355396111791) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (89783267881) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-3736959733) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P04.g q11EdgeS005G030082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3736959737) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-3736959733) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-3736959737)) * (8246337208320000000000) = (-19496032243422470869) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-3736959737) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-19496032243422470869) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-3736959733)) * (8246337208320000000000) = (-19496032222554135521) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-3736959733) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-19496032222554135521) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P04.g q11EdgeS005G030082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-19496032243422470869) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (-19496032222554135521) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0426 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0427 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((89783267881 : Int) * (137438953472) - (43549514003) * (274877906944)) * (274877906944) = (2684239875) * (274877906944) * (137438953472) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (89783267881) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (43549514003) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (2684239875) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((179566535763 : Int) * (1099511627776) - (348396112015) * (549755813888)) * (1099511627776) = (10736959511) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (179566535763) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (348396112015) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10736959511) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P05.g q11EdgeS005G030082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2684239875) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (10736959511) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (68719476736000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (2684239875)) * (68719476736000000000) = (575606262361956663) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2684239875) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (575606262361956663) (68719476736000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (10736959511)) * (103079215104000000000000) = (863409394427496711341) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10736959511) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (863409394427496711341) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P05.g q11EdgeS005G030082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (575606262361956663) (68719476736000000000)), (Li2Lean.P0.Q11Data.N3.frac (863409394427496711341) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0479 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((348396112015 : Int) * (549755813888) - (162090769623) * (1099511627776)) * (1099511627776) = (24214572769) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (348396112015) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (162090769623) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (24214572769) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((43549514003 : Int) * (1099511627776) - (324181539239) * (137438953472)) * (1099511627776) = (24214572785) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (43549514003) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (324181539239) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (24214572785) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P06.g q11EdgeS005G030082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24214572769) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (24214572785) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (24214572769)) * (103079215104000000000000) = (2270116197069535427231) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (24214572769) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2270116197069535427231) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (24214572785)) * (20615843020800000000000) = (454023239713907085443) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (24214572785) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (454023239713907085443) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P06.g q11EdgeS005G030082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2270116197069535427231) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (454023239713907085443) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0530 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((324181539239 : Int) * (1099511627776) - (287433510075) * (1099511627776)) * (274877906944) = (9187007291) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (324181539239) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (287433510075) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (9187007291) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((162090769623 : Int) * (1099511627776) - (287433510071) * (549755813888)) * (1099511627776) = (36748029175) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (162090769623) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (287433510071) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (36748029175) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P07.g q11EdgeS005G030082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9187007291) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (36748029175) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (9187007291)) * (25769803776000000000000) = (861281933522062992709) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (9187007291) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (861281933522062992709) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (36748029175)) * (4123168604160000000000) = (137805109404780078833) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (36748029175) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (137805109404780078833) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P07.g q11EdgeS005G030082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (861281933522062992709) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (137805109404780078833) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((-193621840113 : Int) * (549755813888) - (-145371447769) * (1099511627776)) * (1099511627776) = (97121055425) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (-193621840113) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-145371447769) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (97121055425) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((-193621840109 : Int) * (274877906944) - (-72685723885) * (1099511627776)) * (1099511627776) = (97121055431) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (-193621840109) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-72685723885) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (97121055431) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F01.g q11EdgeS005G030082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (97121055425) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (97121055431) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (97121055425)) * (8246337208320000000000) = (566833989991073573647) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (97121055425) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (566833989991073573647) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (97121055431)) * (206158430208000000000000) = (14170849750652294185921) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (97121055431) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14170849750652294185921) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F01.g q11EdgeS005G030082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (566833989991073573647) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (14170849750652294185921) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((146766803771 : Int) * (1099511627776) - (-193621840109) * (274877906944)) * (1099511627776) = (780689055193) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (146766803771) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-193621840109) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (780689055193) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((293533607545 : Int) * (1099511627776) - (-193621840113) * (549755813888)) * (1099511627776) = (780689055203) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (293533607545) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-193621840113) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (780689055203) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F02.g q11EdgeS005G030082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (780689055193) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (780689055203) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (780689055193)) * (329853488332800000000000) = (50907068532961144398133) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (780689055193) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (50907068532961144398133) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (780689055203)) * (329853488332800000000000) = (50907068533613223073943) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (780689055203) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (50907068533613223073943) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F02.g q11EdgeS005G030082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (50907068532961144398133) (329853488332800000000000)), (Li2Lean.P0.Q11Data.N3.frac (50907068533613223073943) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((28145862989 : Int) * (549755813888) - (293533607545) * (17179869184)) * (549755813888) = (607134008103) * (17179869184) * (549755813888) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (28145862989) (17179869184)) - (Li2Lean.P0.Q11Data.N3.frac (293533607545) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (607134008103) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((1801335231319 : Int) * (274877906944) - (146766803771) * (1099511627776)) * (1099511627776) = (1214268016235) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (1801335231319) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (146766803771) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1214268016235) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F03.g q11EdgeS005G030082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (607134008103) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1214268016235) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (607134008103)) * (274877906944000000000000) = (1353410131516960106667) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (607134008103) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1353410131516960106667) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1214268016235)) * (109951162777600000000000) = (541364052619713278483) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1214268016235) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (541364052619713278483) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F03.g q11EdgeS005G030082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1353410131516960106667) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (541364052619713278483) (109951162777600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0708 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((3328146369031 : Int) * (1099511627776) - (1801335231319) * (1099511627776)) * (68719476736) = (95425696107) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (3328146369031) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1801335231319) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (95425696107) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((416018296131 : Int) * (17179869184) - (28145862989) * (137438953472)) * (137438953472) = (190851392219) * (137438953472) * (17179869184) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (416018296131) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (28145862989) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (190851392219) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F04.g q11EdgeS005G030082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (95425696107) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (190851392219) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (95425696107)) * (1) = (0) * (1) * (68719476736) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (95425696107) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (190851392219)) * (1) = (0) * (1) * (137438953472) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (190851392219) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F04.g q11EdgeS005G030082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (12275452326404775710556160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (12275452326404775710556160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((56561388807 : Int) * (12275452326404775710556160000000000000000000000000) - (6630857666960250660666545884441335945948663419631) * (1099511627776)) * (12275452326404775710556160000000000000000000000000) = (-5999380368971161903002263554827173500880304044631) * (1099511627776) * (12275452326404775710556160000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (56561388807) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (6630857666960250660666545884441335945948663419631) (12275452326404775710556160000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5999380368971161903002263554827173500880304044631) (12275452326404775710556160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (767215770400298481909760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (767215770400298481909760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((14140347315 : Int) * (767215770400298481909760000000000000000000000000) - (414428604169091002398886663745932560876261574689) * (274877906944)) * (767215770400298481909760000000000000000000000000) = (-374961272728679213776913814356021862939249855939) * (274877906944) * (767215770400298481909760000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (14140347315) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (414428604169091002398886663745932560876261574689) (767215770400298481909760000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-374961272728679213776913814356021862939249855939) (767215770400298481909760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082E0.g q11EdgeS005G030082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G030082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F00.g q11EdgeS005G030082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5999380368971161903002263554827173500880304044631) (12275452326404775710556160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-374961272728679213776913814356021862939249855939) (767215770400298481909760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (25769803776000000000000) + (-118921103203) * (1)) * (25769803776000000000000) = (-118921103203) * (1) * (25769803776000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-118921103203) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-118921103203) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (34359738368000000000000) + (-158561469899) * (1)) * (34359738368000000000000) = (-158561469899) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-158561469899) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-158561469899) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-118921103203) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-158561469899) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-118921103203 : Int) * (1) + (0) * (25769803776000000000000)) * (25769803776000000000000) = (-118921103203) * (25769803776000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-118921103203) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-118921103203) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-158561469899 : Int) * (1) + (0) * (34359738368000000000000)) * (34359738368000000000000) = (-158561469899) * (34359738368000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-158561469899) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-158561469899) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-118921103203) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-158561469899) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-118921103203 : Int) * (16492674416640000000000) + (-152765415605831671379) * (25769803776000000000000)) * (137438953472000000000000) = (-1273045130682843145241) * (25769803776000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-118921103203) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-152765415605831671379) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1273045130682843145241) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-158561469899 : Int) * (16492674416640000000000) + (-152765411754384681197) * (34359738368000000000000)) * (412316860416000000000000) = (-3819135295762354668713) * (34359738368000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-158561469899) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-152765411754384681197) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3819135295762354668713) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1273045130682843145241) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3819135295762354668713) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-1273045130682843145241 : Int) * (103079215104000000000000) + (-992886513315577130891) * (137438953472000000000000)) * (412316860416000000000000) = (-7790681445310837959287) * (137438953472000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-1273045130682843145241) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-992886513315577130891) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-7790681445310837959287) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-3819135295762354668713 : Int) * (412316860416000000000000) + (-3971545868465661389167) * (412316860416000000000000)) * (3435973836800000000000) = (-64922343035233467149) * (412316860416000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-3819135295762354668713) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-3971545868465661389167) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-64922343035233467149) (3435973836800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-7790681445310837959287) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-64922343035233467149) (3435973836800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-7790681445310837959287 : Int) * (8246337208320000000000) + (-19496032243422470869) * (412316860416000000000000)) * (412316860416000000000000) = (-8765483057481961502737) * (412316860416000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-7790681445310837959287) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-19496032243422470869) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-8765483057481961502737) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-64922343035233467149 : Int) * (8246337208320000000000) + (-19496032222554135521) * (3435973836800000000000)) * (41231686041600000000000) = (-876548277535572283393) * (3435973836800000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-64922343035233467149) (3435973836800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-19496032222554135521) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-876548277535572283393) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P04.g q11EdgeS005G030082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8765483057481961502737) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-876548277535572283393) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (68719476736000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-8765483057481961502737 : Int) * (68719476736000000000) + (575606262361956663) * (412316860416000000000000)) * (412316860416000000000000) = (-5311845483310221524737) * (412316860416000000000000) * (68719476736000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-8765483057481961502737) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (575606262361956663) (68719476736000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5311845483310221524737) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-876548277535572283393 : Int) * (103079215104000000000000) + (863409394427496711341) * (41231686041600000000000)) * (206158430208000000000000) = (-2655922598822867994283) * (41231686041600000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-876548277535572283393) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (863409394427496711341) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2655922598822867994283) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P04.g q11EdgeS005G030082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P05.g q11EdgeS005G030082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5311845483310221524737) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2655922598822867994283) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-5311845483310221524737 : Int) * (103079215104000000000000) + (2270116197069535427231) * (412316860416000000000000)) * (412316860416000000000000) = (3768619304967920184187) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-5311845483310221524737) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2270116197069535427231) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3768619304967920184187) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-2655922598822867994283 : Int) * (20615843020800000000000) + (454023239713907085443) * (206158430208000000000000)) * (206158430208000000000000) = (1884309798316202860147) * (206158430208000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-2655922598822867994283) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (454023239713907085443) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1884309798316202860147) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P04.g q11EdgeS005G030082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P05.g q11EdgeS005G030082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P06.g q11EdgeS005G030082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3768619304967920184187) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1884309798316202860147) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((3768619304967920184187 : Int) * (25769803776000000000000) + (861281933522062992709) * (412316860416000000000000)) * (412316860416000000000000) = (17549130241320928067531) * (412316860416000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (3768619304967920184187) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (861281933522062992709) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17549130241320928067531) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((1884309798316202860147 : Int) * (4123168604160000000000) + (137805109404780078833) * (206158430208000000000000)) * (206158430208000000000000) = (8774565268555206801797) * (206158430208000000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (1884309798316202860147) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (137805109404780078833) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8774565268555206801797) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P04.g q11EdgeS005G030082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P05.g q11EdgeS005G030082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P06.g q11EdgeS005G030082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P07.g q11EdgeS005G030082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17549130241320928067531) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8774565268555206801797) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (17549130241320928067531)) * (206158430208000000000000) = (17549130241320928067531) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17549130241320928067531) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17549130241320928067531) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (8774565268555206801797)) * (103079215104000000000000) = (8774565268555206801797) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (8774565268555206801797) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8774565268555206801797) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P04.g q11EdgeS005G030082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P05.g q11EdgeS005G030082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P06.g q11EdgeS005G030082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P07.g q11EdgeS005G030082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17549130241320928067531) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8774565268555206801797) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (12275452326404775710556160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (589221711667429234106695680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-5999380368971161903002263554827173500880304044631 : Int) * (103079215104000000000000) - (8774565268555206801797) * (12275452326404775710556160000000000000000000000000)) * (589221711667429234106695680000000000000000000000000) = (-338127453431007379599991789890409348815366166407913) * (12275452326404775710556160000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-5999380368971161903002263554827173500880304044631) (12275452326404775710556160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (8774565268555206801797) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-338127453431007379599991789890409348815366166407913) (589221711667429234106695680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (767215770400298481909760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (1178443423334858468213391360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-374961272728679213776913814356021862939249855939 : Int) * (206158430208000000000000) - (17549130241320928067531) * (767215770400298481909760000000000000000000000000)) * (1178443423334858468213391360000000000000000000000000) = (-676254904661241764220081526858389779436673862706679) * (767215770400298481909760000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-374961272728679213776913814356021862939249855939) (767215770400298481909760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17549130241320928067531) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-676254904661241764220081526858389779436673862706679) (1178443423334858468213391360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082E0.g q11EdgeS005G030082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G030082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F00.g q11EdgeS005G030082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P04.g q11EdgeS005G030082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P05.g q11EdgeS005G030082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P06.g q11EdgeS005G030082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P07.g q11EdgeS005G030082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-338127453431007379599991789890409348815366166407913) (589221711667429234106695680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-676254904661241764220081526858389779436673862706679) (1178443423334858468213391360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (8246337208320000000000) + (566833989991073573647) * (1)) * (8246337208320000000000) = (566833989991073573647) * (1) * (8246337208320000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (566833989991073573647) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (566833989991073573647) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (14170849750652294185921) * (1)) * (206158430208000000000000) = (14170849750652294185921) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (14170849750652294185921) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14170849750652294185921) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F01.g q11EdgeS005G030082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (566833989991073573647) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (14170849750652294185921) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((566833989991073573647 : Int) * (329853488332800000000000) + (50907068532961144398133) * (8246337208320000000000)) * (329853488332800000000000) = (73580428132604087344013) * (8246337208320000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (566833989991073573647) (8246337208320000000000)) + (Li2Lean.P0.Q11Data.N3.frac (50907068532961144398133) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (73580428132604087344013) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((14170849750652294185921 : Int) * (329853488332800000000000) + (50907068533613223073943) * (206158430208000000000000)) * (549755813888000000000000) = (122634046891094822952361) * (206158430208000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (14170849750652294185921) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (50907068533613223073943) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (122634046891094822952361) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F01.g q11EdgeS005G030082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F02.g q11EdgeS005G030082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (73580428132604087344013) (329853488332800000000000)), (Li2Lean.P0.Q11Data.N3.frac (122634046891094822952361) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((73580428132604087344013 : Int) * (274877906944000000000000) + (1353410131516960106667) * (329853488332800000000000)) * (1649267441664000000000000) = (376022601452122197360067) * (329853488332800000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (73580428132604087344013) (329853488332800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1353410131516960106667) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (376022601452122197360067) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((122634046891094822952361 : Int) * (109951162777600000000000) + (541364052619713278483) * (549755813888000000000000)) * (68719476736000000000000) = (15667608394274173668097) * (549755813888000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (122634046891094822952361) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (541364052619713278483) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (15667608394274173668097) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F01.g q11EdgeS005G030082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F02.g q11EdgeS005G030082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F03.g q11EdgeS005G030082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (376022601452122197360067) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (15667608394274173668097) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((376022601452122197360067 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (376022601452122197360067) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (376022601452122197360067) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (376022601452122197360067) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((15667608394274173668097 : Int) * (1) + (0) * (68719476736000000000000)) * (68719476736000000000000) = (15667608394274173668097) * (68719476736000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (15667608394274173668097) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (15667608394274173668097) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F01.g q11EdgeS005G030082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F02.g q11EdgeS005G030082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F03.g q11EdgeS005G030082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F04.g q11EdgeS005G030082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (376022601452122197360067) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (15667608394274173668097) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (589221711667429234106695680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (1178443423334858468213391360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-338127453431007379599991789890409348815366166407913 : Int) * (68719476736000000000000) - (15667608394274173668097) * (589221711667429234106695680000000000000000000000000)) * (1178443423334858468213391360000000000000000000000000) = (-944932594012476215318522447895192519327630526175201) * (589221711667429234106695680000000000000000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-338127453431007379599991789890409348815366166407913) (589221711667429234106695680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (15667608394274173668097) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-944932594012476215318522447895192519327630526175201) (1178443423334858468213391360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (1178443423334858468213391360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (9427547386678867745707130880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-676254904661241764220081526858389779436673862706679 : Int) * (1649267441664000000000000) - (376022601452122197360067) * (1178443423334858468213391360000000000000000000000000)) * (9427547386678867745707130880000000000000000000000000) = (-7559460734433845880071724045730547248600523470012807) * (1178443423334858468213391360000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-676254904661241764220081526858389779436673862706679) (1178443423334858468213391360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (376022601452122197360067) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-7559460734433845880071724045730547248600523470012807) (9427547386678867745707130880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082E0.g q11EdgeS005G030082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G030082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F00.g q11EdgeS005G030082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P04.g q11EdgeS005G030082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P05.g q11EdgeS005G030082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P06.g q11EdgeS005G030082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P07.g q11EdgeS005G030082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F01.g q11EdgeS005G030082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F02.g q11EdgeS005G030082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F03.g q11EdgeS005G030082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F04.g q11EdgeS005G030082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-944932594012476215318522447895192519327630526175201) (1178443423334858468213391360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-7559460734433845880071724045730547248600523470012807) (9427547386678867745707130880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-335538034223) * (51539607552000000000000)) * (51539607552000000000000) = (20190358924628583314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-335538034223) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (20190358924628583314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-335538034305) * (103079215104000000000000)) * (103079215104000000000000) = (40380717857029219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-335538034305) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (40380717857029219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G030082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20190358924628583314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (40380717857029219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (20190358924628583314171)) * (25769803776000000000000) = (20190358924628583314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20190358924628583314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20190358924628583314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (40380717857029219454039)) * (51539607552000000000000) = (40380717857029219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (40380717857029219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (40380717857029219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G030082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20190358924628583314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (40380717857029219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (1178443423334858468213391360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (392814474444952822737797120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-944932594012476215318522447895192519327630526175201 : Int) * (51539607552000000000000) - (40380717857029219454039) * (1178443423334858468213391360000000000000000000000000)) * (392814474444952822737797120000000000000000000000000) = (-622743368450532385617965106279464008628856985287567) * (1178443423334858468213391360000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-944932594012476215318522447895192519327630526175201) (1178443423334858468213391360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (40380717857029219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-622743368450532385617965106279464008628856985287567) (392814474444952822737797120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (9427547386678867745707130880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (9427547386678867745707130880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-7559460734433845880071724045730547248600523470012807 : Int) * (25769803776000000000000) - (20190358924628583314171) * (9427547386678867745707130880000000000000000000000000)) * (9427547386678867745707130880000000000000000000000000) = (-14945840823725161215408815492504408671211382845012807) * (9427547386678867745707130880000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-7559460734433845880071724045730547248600523470012807) (9427547386678867745707130880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20190358924628583314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-14945840823725161215408815492504408671211382845012807) (9427547386678867745707130880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082E0.g q11EdgeS005G030082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G030082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F00.g q11EdgeS005G030082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P04.g q11EdgeS005G030082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P05.g q11EdgeS005G030082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P06.g q11EdgeS005G030082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P07.g q11EdgeS005G030082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F01.g q11EdgeS005G030082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F02.g q11EdgeS005G030082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F03.g q11EdgeS005G030082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F04.g q11EdgeS005G030082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G030082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-622743368450532385617965106279464008628856985287567) (392814474444952822737797120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-14945840823725161215408815492504408671211382845012807) (9427547386678867745707130880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G030082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-622743368450532385617965106279464008628856985287567) (392814474444952822737797120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-14945840823725161215408815492504408671211382845012807) (9427547386678867745707130880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G030082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082E0.g q11EdgeS005G030082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G030082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F00.g q11EdgeS005G030082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P04.g q11EdgeS005G030082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P05.g q11EdgeS005G030082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P06.g q11EdgeS005G030082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P07.g q11EdgeS005G030082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F01.g q11EdgeS005G030082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F02.g q11EdgeS005G030082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F03.g q11EdgeS005G030082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F04.g q11EdgeS005G030082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G030082FS48.v))) q11EdgeS005G030082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082E0.g q11EdgeS005G030082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G030082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F00.g q11EdgeS005G030082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P00.g q11EdgeS005G030082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P01.g q11EdgeS005G030082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P02.g q11EdgeS005G030082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P03.g q11EdgeS005G030082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P04.g q11EdgeS005G030082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P05.g q11EdgeS005G030082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P06.g q11EdgeS005G030082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082P07.g q11EdgeS005G030082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F01.g q11EdgeS005G030082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F02.g q11EdgeS005G030082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F03.g q11EdgeS005G030082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G030082F04.g q11EdgeS005G030082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G030082FS48.v))) = q11EdgeS005G030082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G030082DCore_exact : q11DIcore q11EdgeS005G030082Xp q11EdgeS005G030082Yp q11EdgeS005G030082PE q11EdgeS005G030082FE q11EdgeS005G030082E0 q11EdgeS005G030082E2 q11LiteralS005G030082FS48 = q11EdgeS005G030082D := by
  refine q11DICore082_exact q11EdgeS005G030082Xp q11EdgeS005G030082Yp q11EdgeS005G030082PE q11EdgeS005G030082FE q11EdgeS005G030082E0 q11EdgeS005G030082E2 q11LiteralS005G030082FS48 q11EdgeGlobals082L11 q11EdgeS005G030082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G030082Xp = N3.frac (-2691334120031100000) (4682713442384634289) := by simp only [q11EdgeS005G030082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G030082Yp = N3.frac (-957841378306081252181) (936542688476926857800) := by simp only [q11EdgeS005G030082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G030082FS48.c0 = N3.frac (-141090991137340456873327233568043000851957352531581848255011408427971740806102942454203436720755691699488460010533925998818863229372189846535029644065414776991125243645522101704966618290085238767460841133273667636730189930889276900000213070564828064901341307432343674653576036277530606452831620154577183658305042012161975987173301760562093457060286325025260640548538999734417582146894587265706863139638304860802998360261209841291098130255464810374849271863278750088708501595686824244031903925770586961411300218679459328635238464075382422139373649938762132701450450852596657367363314036205474196929094956837250488537649555169671906838069717162876836401295954192453732395811232773884166448237936705340003493978055920707244521423821034772093078118323075196998798048711496659834405100007216578365216754865644638095677641071225189556718488282377405969025791140329395690941048733307482262267031598565119) (152715788177385111536598891317575653410630920567212677093329649672451508760541549918348660979213314143596765508038447882991602113030567465448287390284588317403125112961123156722409913254649126844966095317573587252504296945766958129413623211278205360559078181346354004164877079983340818391738419796907638204043635172489886609427498896773091849108806948858168760793239736724299660949930457776082687833873923887189762431986276776726724584092098696368501617349539941007201572308558742999557497858125062067500479923946781643900318399600360119594376465843386736471666062368540285258985138909719757662076215045207531833380785013435302826503482640655651660903553857801947979049646914476403119017515611908865165263821015785380394796080515744062963697929474367489829215289029793400209693425225018708600824244648311151206410790696101451754331439127779430376925555717531096724808266848229925737732968401434881) := by simp only [q11LiteralS005G030082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G030082FS48.c1 = N3.frac (467099756628674335162113985786873814720311189070335886456431195196790206204893508590080156724429113074641121716199479227207085634786050311430387548610290422226996117204610859156817507653430838529703398243022394673989260185464133795893740574952041715258051711712219408449728197625747482611713752928462889158236834142175238298011627760586786241585822180261744708357694661761382515720697203933772872864703794895070982596197333791002958435386353313439655345839745567260339081125637849747252350287163591495235343984339711948858304101726952070291070973645524767044305595643809226208597184894613556750815849333084238229528572380910652517535683922806061416691617530525662254016253298952402991230288166365281494715653666409686003838782357971434947620113093571329332114423702724958132230656072542082831525875191466413702949775757041408054700253138143500867986945673034588402301061679546844609193439787958550380684225966765391) (715124274162605670807784031590174015118018542094229516671525563823919013610551143961253447517865113995431048937169584758385310573941871699058975870703976005969554634392877183603347853458959142621739427426339443153042865408748933557236294489175437194310341334974115231770961821849959720782062747657602738023114962996043941174567992904067294360931048597714814652083307401037137912507780032705693394649319372160019438975038099503016618396333425389176544201556956595854900181139229918135235876000496962563847764802730649199236922709328383914569216662957418898018386165123183596245317309839228863423293079998280934233539608151102927852912995171383733127295126585923445910949375355509225113884721310291182684279412432538412255624740644735946000962623341201824985210201426903647768721105306764862985960438688519408507019540861532111847045108694252569996392647743656584815604304267066103539235126134616090119315774033234609) := by simp only [q11LiteralS005G030082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G030082FS48.s0 = N3.frac (58441801636524475466608636725694452405106553688134392267331464363547178161410901743625746325813887900891729033147028315006508261225393755314887940650033291751867542835481843102094714364274132951782413685642019132472542906326297550325443105986333442750895398596395877972556763320583580579700648612087621600465991011964997509204875663599066067790702645508472851269988580710404493605256437623213678894128357519663316789625827603898816132546330300472752102793228972822311782975404044216847525940841125116780883185088490897453538037599711283438072144598291473607742464810471408924259885988533630002356574376736423708745412307814248692513828603681241982656405353327095887623088489935393803611864828331972343284196660426543167803752127960217296777139526156094658241600525165188621152325434769304037608087712442786805066358316011374454376492948428459750000838604547075916919269173232383115552336000000000) (152715788177385111536598891317575653410630920567212677093329649672451508760541549918348660979213314143596765508038447882991602113030567465448287390284588317403125112961123156722409913254649126844966095317573587252504296945766958129413623211278205360559078181346354004164877079983340818391738419796907638204043635172489886609427498896773091849108806948858168760793239736724299660949930457776082687833873923887189762431986276776726724584092098696368501617349539941007201572308558742999557497858125062067500479923946781643900318399600360119594376465843386736471666062368540285258985138909719757662076215045207531833380785013435302826503482640655651660903553857801947979049646914476403119017515611908865165263821015785380394796080515744062963697929474367489829215289029793400209693425225018708600824244648311151206410790696101451754331439127779430376925555717531096724808266848229925737732968401434881) := by simp only [q11LiteralS005G030082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G030082FS48.s1 = N3.frac (-541498425532361827092874592766008281781358061746356845620984767819998966960133565648247648000046388046106248018592890069093472532021010961939421666641646647328587140966444856876383294921579918058175989140809748177786599882853168254289767313271017859242738642046671858610857317001064463021576455470449405041019029158227007048939547961849594102739857815061329336065583954252951096794327598224927721374694319213485577703929022227466409218436838288213886497971154505530120431618024629684922375358035267071269993323854517876480892503053455430418277148211593573672084411003012551823711039132355408373513805050208419129499475705586759230549699598247480857761505953472777698268361783601143370321556449535822891523627988275532372960026902825943976870748952442839099093144506892756931837765203596368650774882259847610510653007201833023612647129525801770380225532591897366468259120802180716544646919606316726882975127000000000) (715124274162605670807784031590174015118018542094229516671525563823919013610551143961253447517865113995431048937169584758385310573941871699058975870703976005969554634392877183603347853458959142621739427426339443153042865408748933557236294489175437194310341334974115231770961821849959720782062747657602738023114962996043941174567992904067294360931048597714814652083307401037137912507780032705693394649319372160019438975038099503016618396333425389176544201556956595854900181139229918135235876000496962563847764802730649199236922709328383914569216662957418898018386165123183596245317309839228863423293079998280934233539608151102927852912995171383733127295126585923445910949375355509225113884721310291182684279412432538412255624740644735946000962623341201824985210201426903647768721105306764862985960438688519408507019540861532111847045108694252569996392647743656584815604304267066103539235126134616090119315774033234609) := by simp only [q11LiteralS005G030082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G030082FS48.v.lo = N3.frac (-335538034305) (1099511627776) := by simp only [q11LiteralS005G030082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G030082FS48.v.hi = N3.frac (-335538034223) (1099511627776) := by simp only [q11LiteralS005G030082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G030082FS48.d.lo = N3.frac (35984056229) (549755813888) := by simp only [q11LiteralS005G030082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G030082FS48.d.hi = N3.frac (71968113315) (1099511627776) := by simp only [q11LiteralS005G030082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G030082P00.g.lo = N3.frac (180727044731) (1099511627776) := by simp only [q11EdgeS005G030082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G030082P00.g.hi = N3.frac (90363522587) (549755813888) := by simp only [q11EdgeS005G030082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G030082P00.l.lo = N3.frac (-300969296137) (549755813888) := by simp only [q11EdgeS005G030082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G030082P00.l.hi = N3.frac (-1203877181205) (2199023255552) := by simp only [q11EdgeS005G030082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G030082P00.a.lo = N3.frac (-8132935831) (17179869184) := by simp only [q11EdgeS005G030082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G030082P00.a.hi = N3.frac (-260253946591) (549755813888) := by simp only [q11EdgeS005G030082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G030082PE.getD 0 dflt).g.lo = q11EdgeS005G030082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G030082PE.getD 0 dflt).g.lo = N3.frac (180727044731) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G030082PE.getD 0 dflt).g.hi = q11EdgeS005G030082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G030082PE.getD 0 dflt).g.hi = N3.frac (90363522587) (549755813888) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G030082PE.getD 0 dflt).l.lo = q11EdgeS005G030082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G030082PE.getD 0 dflt).l.lo = N3.frac (-300969296137) (549755813888) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G030082PE.getD 0 dflt).l.hi = q11EdgeS005G030082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G030082PE.getD 0 dflt).l.hi = N3.frac (-1203877181205) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G030082PE.getD 0 dflt).a.lo = q11EdgeS005G030082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G030082PE.getD 0 dflt).a.lo = N3.frac (-8132935831) (17179869184) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G030082PE.getD 0 dflt).a.hi = q11EdgeS005G030082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G030082PE.getD 0 dflt).a.hi = N3.frac (-260253946591) (549755813888) := hBridge33.trans hBridge22
  have hInt35 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-2691334120031100000 : Int) * 1 < (0 : Int) * 4682713442384634289 := by decide +kernel
  have hBridge38 : q11EdgeS005G030082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-2691334120031100000 : Int) * (-1203877181205 : Int) * (321793617465305352386803400704 : Int) = (101251116690746243591733609375 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) = N3.frac (101251116690746243591733609375) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-2691334120031100000 : Int) * (-300969296137 : Int) * (80448404366326338096700850176 : Int) = (25312779242976638735933146875 : Int) * 4682713442384634289 * 549755813888 := by decide +kernel
  have hBridge48 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) = N3.frac (25312779242976638735933146875) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (936542688476926857800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-957841378306081252181 : Int) * 1 < (0 : Int) * 936542688476926857800 := by decide +kernel
  have hBridge52 : q11EdgeS005G030082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-957841378306081252181 : Int) * (-260253946591 : Int) * (514869787944488563818885441126400 : Int) = (249281998912320696255620376264971 : Int) * 936542688476926857800 * 549755813888 := by decide +kernel
  have hBridge57 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi) = N3.frac (249281998912320696255620376264971) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (16089680873265267619340170035200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-957841378306081252181 : Int) * (-8132935831 : Int) * (16089680873265267619340170035200 : Int) = (7790062466039954301060201797411 : Int) * 936542688476926857800 * 17179869184 := by decide +kernel
  have hBridge62 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo) = N3.frac (7790062466039954301060201797411) (16089680873265267619340170035200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((101251116690746243591733609375 : Int) * 514869787944488563818885441126400 + (249281998912320696255620376264971 : Int) * 321793617465305352386803400704) * (514869787944488563818885441126400 : Int) = (411283785617514686002394151264971 : Int) * 321793617465305352386803400704 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) = N3.frac (411283785617514686002394151264971) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (16089680873265267619340170035200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (16089680873265267619340170035200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((25312779242976638735933146875 : Int) * 16089680873265267619340170035200 + (7790062466039954301060201797411 : Int) * 80448404366326338096700850176) * (16089680873265267619340170035200 : Int) = (12852618314635282048246831172411 : Int) * 80448404366326338096700850176 * 16089680873265267619340170035200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) = N3.frac (12852618314635282048246831172411) (16089680873265267619340170035200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G030082P01.g.lo = N3.frac (248681960845) (1099511627776) := by simp only [q11EdgeS005G030082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G030082P01.g.hi = N3.frac (248681960847) (1099511627776) := by simp only [q11EdgeS005G030082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G030082P01.l.lo = N3.frac (-482017691593) (1099511627776) := by simp only [q11EdgeS005G030082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G030082P01.l.hi = N3.frac (-60252211449) (137438953472) := by simp only [q11EdgeS005G030082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G030082P01.a.lo = N3.frac (-355544472879) (549755813888) := by simp only [q11EdgeS005G030082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G030082P01.a.hi = N3.frac (-177772236439) (274877906944) := by simp only [q11EdgeS005G030082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G030082PE.getD 1 dflt).g.lo = q11EdgeS005G030082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G030082PE.getD 1 dflt).g.lo = N3.frac (248681960845) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G030082PE.getD 1 dflt).g.hi = q11EdgeS005G030082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G030082PE.getD 1 dflt).g.hi = N3.frac (248681960847) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G030082PE.getD 1 dflt).l.lo = q11EdgeS005G030082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G030082PE.getD 1 dflt).l.lo = N3.frac (-482017691593) (1099511627776) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G030082PE.getD 1 dflt).l.hi = q11EdgeS005G030082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G030082PE.getD 1 dflt).l.hi = N3.frac (-60252211449) (137438953472) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G030082PE.getD 1 dflt).a.lo = q11EdgeS005G030082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G030082PE.getD 1 dflt).a.lo = N3.frac (-355544472879) (549755813888) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G030082PE.getD 1 dflt).a.hi = q11EdgeS005G030082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G030082PE.getD 1 dflt).a.hi = N3.frac (-177772236439) (274877906944) := hBridge89.trans hBridge78
  have hInt91 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-2691334120031100000 : Int) * (-60252211449 : Int) * (20112101091581584524175212544 : Int) = (5067463515000693239251996875 : Int) * 4682713442384634289 * 137438953472 := by decide +kernel
  have hBridge95 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) = N3.frac (5067463515000693239251996875) (20112101091581584524175212544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2691334120031100000 : Int) * (-482017691593 : Int) * (160896808732652676193401700352 : Int) = (40539708120089650105266946875 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge100 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) = N3.frac (40539708120089650105266946875) (160896808732652676193401700352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-957841378306081252181 : Int) * (-177772236439 : Int) * (257434893972244281909442720563200 : Int) = (170277603975286321674265916423459 : Int) * 936542688476926857800 * 274877906944 := by decide +kernel
  have hBridge105 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi) = N3.frac (170277603975286321674265916423459) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-957841378306081252181 : Int) * (-355544472879 : Int) * (514869787944488563818885441126400 : Int) = (340555207951530484726837914099099 : Int) * 936542688476926857800 * 549755813888 := by decide +kernel
  have hBridge110 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo) = N3.frac (340555207951530484726837914099099) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((5067463515000693239251996875 : Int) * 257434893972244281909442720563200 + (170277603975286321674265916423459 : Int) * 20112101091581584524175212544) * (257434893972244281909442720563200 : Int) = (235141136967295195136691476423459 : Int) * 20112101091581584524175212544 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) = N3.frac (235141136967295195136691476423459) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((40539708120089650105266946875 : Int) * 514869787944488563818885441126400 + (340555207951530484726837914099099 : Int) * 160896808732652676193401700352) * (514869787944488563818885441126400 : Int) = (470282273935817365063692144099099 : Int) * 160896808732652676193401700352 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) = N3.frac (470282273935817365063692144099099) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G030082P02.g.lo = N3.frac (300744264223) (1099511627776) := by simp only [q11EdgeS005G030082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G030082P02.g.hi = N3.frac (150372132113) (549755813888) := by simp only [q11EdgeS005G030082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G030082P02.l.lo = N3.frac (-350148683247) (1099511627776) := by simp only [q11EdgeS005G030082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G030082P02.l.hi = N3.frac (-175074341623) (549755813888) := by simp only [q11EdgeS005G030082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G030082P02.a.lo = N3.frac (-431191192375) (549755813888) := by simp only [q11EdgeS005G030082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G030082P02.a.hi = N3.frac (-862382384747) (1099511627776) := by simp only [q11EdgeS005G030082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G030082PE.getD 2 dflt).g.lo = q11EdgeS005G030082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G030082PE.getD 2 dflt).g.lo = N3.frac (300744264223) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G030082PE.getD 2 dflt).g.hi = q11EdgeS005G030082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G030082PE.getD 2 dflt).g.hi = N3.frac (150372132113) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G030082PE.getD 2 dflt).l.lo = q11EdgeS005G030082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G030082PE.getD 2 dflt).l.lo = N3.frac (-350148683247) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G030082PE.getD 2 dflt).l.hi = q11EdgeS005G030082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G030082PE.getD 2 dflt).l.hi = N3.frac (-175074341623) (549755813888) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G030082PE.getD 2 dflt).a.lo = q11EdgeS005G030082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G030082PE.getD 2 dflt).a.lo = N3.frac (-431191192375) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G030082PE.getD 2 dflt).a.hi = q11EdgeS005G030082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G030082PE.getD 2 dflt).a.hi = N3.frac (-862382384747) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-2691334120031100000 : Int) * (-175074341623 : Int) * (80448404366326338096700850176 : Int) = (14724485910998777774514853125 : Int) * 4682713442384634289 * 549755813888 := by decide +kernel
  have hBridge143 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) = N3.frac (14724485910998777774514853125) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-2691334120031100000 : Int) * (-350148683247 : Int) * (160896808732652676193401700352 : Int) = (29448971822081659740280678125 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) = N3.frac (29448971822081659740280678125) (160896808732652676193401700352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-957841378306081252181 : Int) * (-862382384747 : Int) * (1029739575888977127637770882252800 : Int) = (826025532032951741548198674883207 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi) = N3.frac (826025532032951741548198674883207) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (20594791517779542552755417645056 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-957841378306081252181 : Int) * (-431191192375 : Int) * (20594791517779542552755417645056 : Int) = (16520510640716505313662338372795 : Int) * 936542688476926857800 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo) = N3.frac (16520510640716505313662338372795) (20594791517779542552755417645056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((14724485910998777774514853125 : Int) * 1029739575888977127637770882252800 + (826025532032951741548198674883207 : Int) * 80448404366326338096700850176) * (1029739575888977127637770882252800 : Int) = (1014498951693736097061988794883207 : Int) * 80448404366326338096700850176 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) = N3.frac (1014498951693736097061988794883207) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (20594791517779542552755417645056 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (20594791517779542552755417645056 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((29448971822081659740280678125 : Int) * 20594791517779542552755417645056 + (16520510640716505313662338372795 : Int) * 160896808732652676193401700352) * (20594791517779542552755417645056 : Int) = (20289979033942957760418265172795 : Int) * 160896808732652676193401700352 * 20594791517779542552755417645056 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) = N3.frac (20289979033942957760418265172795) (20594791517779542552755417645056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G030082P03.g.lo = N3.frac (336204255875) (1099511627776) := by simp only [q11EdgeS005G030082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G030082P03.g.hi = N3.frac (168102128383) (549755813888) := by simp only [q11EdgeS005G030082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G030082P03.l.lo = N3.frac (-435461875791) (2199023255552) := by simp only [q11EdgeS005G030082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G030082P03.l.hi = N3.frac (-217730936503) (1099511627776) := by simp only [q11EdgeS005G030082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G030082P03.a.lo = N3.frac (-981206393175) (1099511627776) := by simp only [q11EdgeS005G030082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G030082P03.a.hi = N3.frac (-981206393173) (1099511627776) := by simp only [q11EdgeS005G030082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G030082PE.getD 3 dflt).g.lo = q11EdgeS005G030082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G030082PE.getD 3 dflt).g.lo = N3.frac (336204255875) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G030082PE.getD 3 dflt).g.hi = q11EdgeS005G030082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G030082PE.getD 3 dflt).g.hi = N3.frac (168102128383) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G030082PE.getD 3 dflt).l.lo = q11EdgeS005G030082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G030082PE.getD 3 dflt).l.lo = N3.frac (-435461875791) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G030082PE.getD 3 dflt).l.hi = q11EdgeS005G030082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G030082PE.getD 3 dflt).l.hi = N3.frac (-217730936503) (1099511627776) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G030082PE.getD 3 dflt).a.lo = q11EdgeS005G030082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G030082PE.getD 3 dflt).a.lo = N3.frac (-981206393175) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G030082PE.getD 3 dflt).a.hi = q11EdgeS005G030082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G030082PE.getD 3 dflt).a.hi = N3.frac (-981206393173) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-2691334120031100000 : Int) * (-217730936503 : Int) * (160896808732652676193401700352 : Int) = (18312084324901525452663853125 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge191 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) = N3.frac (18312084324901525452663853125) (160896808732652676193401700352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-2691334120031100000 : Int) * (-435461875791 : Int) * (321793617465305352386803400704 : Int) = (36624168884033223539284378125 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) = N3.frac (36624168884033223539284378125) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-957841378306081252181 : Int) * (-981206393173 : Int) * (1029739575888977127637770882252800 : Int) = (939840084039564993864394449760313 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi) = N3.frac (939840084039564993864394449760313) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (41189583035559085105510835290112 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-957841378306081252181 : Int) * (-981206393175 : Int) * (41189583035559085105510835290112 : Int) = (37593603361659227064840264490587 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo) = N3.frac (37593603361659227064840264490587) (41189583035559085105510835290112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((18312084324901525452663853125 : Int) * 1029739575888977127637770882252800 + (939840084039564993864394449760313 : Int) * 160896808732652676193401700352) * (1029739575888977127637770882252800 : Int) = (1057037423718934756761443109760313 : Int) * 160896808732652676193401700352 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) = N3.frac (1057037423718934756761443109760313) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (41189583035559085105510835290112 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (41189583035559085105510835290112 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((36624168884033223539284378125 : Int) * 41189583035559085105510835290112 + (37593603361659227064840264490587 : Int) * 321793617465305352386803400704) * (41189583035559085105510835290112 : Int) = (42281496978815479677868664890587 : Int) * 321793617465305352386803400704 * 41189583035559085105510835290112 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) = N3.frac (42281496978815479677868664890587) (41189583035559085105510835290112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G030082P04.g.lo = N3.frac (355396111789) (1099511627776) := by simp only [q11EdgeS005G030082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G030082P04.g.hi = N3.frac (355396111791) (1099511627776) := by simp only [q11EdgeS005G030082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G030082P04.l.lo = N3.frac (-45231263203) (549755813888) := by simp only [q11EdgeS005G030082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G030082P04.l.hi = N3.frac (-90462526405) (1099511627776) := by simp only [q11EdgeS005G030082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G030082P04.a.lo = N3.frac (-1074965165569) (1099511627776) := by simp only [q11EdgeS005G030082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G030082P04.a.hi = N3.frac (-1074965165567) (1099511627776) := by simp only [q11EdgeS005G030082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G030082PE.getD 4 dflt).g.lo = q11EdgeS005G030082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G030082PE.getD 4 dflt).g.lo = N3.frac (355396111789) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G030082PE.getD 4 dflt).g.hi = q11EdgeS005G030082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G030082PE.getD 4 dflt).g.hi = N3.frac (355396111791) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G030082PE.getD 4 dflt).l.lo = q11EdgeS005G030082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G030082PE.getD 4 dflt).l.lo = N3.frac (-45231263203) (549755813888) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G030082PE.getD 4 dflt).l.hi = q11EdgeS005G030082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G030082PE.getD 4 dflt).l.hi = N3.frac (-90462526405) (1099511627776) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G030082PE.getD 4 dflt).a.lo = q11EdgeS005G030082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G030082PE.getD 4 dflt).a.lo = N3.frac (-1074965165569) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G030082PE.getD 4 dflt).a.hi = q11EdgeS005G030082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G030082PE.getD 4 dflt).a.hi = N3.frac (-1074965165567) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-2691334120031100000 : Int) * (-90462526405 : Int) * (160896808732652676193401700352 : Int) = (7608277621812213224099859375 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge239 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) = N3.frac (7608277621812213224099859375) (160896808732652676193401700352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-2691334120031100000 : Int) * (-45231263203 : Int) * (80448404366326338096700850176 : Int) = (3804138810948158707675415625 : Int) * 4682713442384634289 * 549755813888 := by decide +kernel
  have hBridge244 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) = N3.frac (3804138810948158707675415625) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-957841378306081252181 : Int) * (-1074965165567 : Int) * (1029739575888977127637770882252800 : Int) = (1029646115817720115253703344851627 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi) = N3.frac (1029646115817720115253703344851627) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-957841378306081252181 : Int) * (-1074965165569 : Int) * (1029739575888977127637770882252800 : Int) = (1029646115819635798010315507355989 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo) = N3.frac (1029646115819635798010315507355989) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((7608277621812213224099859375 : Int) * 1029739575888977127637770882252800 + (1029646115817720115253703344851627 : Int) * 160896808732652676193401700352) * (1029739575888977127637770882252800 : Int) = (1078339092597318279887942444851627 : Int) * 160896808732652676193401700352 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)) = N3.frac (1078339092597318279887942444851627) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((3804138810948158707675415625 : Int) * 1029739575888977127637770882252800 + (1029646115819635798010315507355989 : Int) * 80448404366326338096700850176) * (1029739575888977127637770882252800 : Int) = (1078339092599772229468560827355989 : Int) * 80448404366326338096700850176 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)) = N3.frac (1078339092599772229468560827355989) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G030082P05.g.lo = N3.frac (89783267881) (274877906944) := by simp only [q11EdgeS005G030082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G030082P05.g.hi = N3.frac (179566535763) (549755813888) := by simp only [q11EdgeS005G030082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G030082P05.l.lo = N3.frac (29344283965) (1099511627776) := by simp only [q11EdgeS005G030082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G030082P05.l.hi = N3.frac (58688567931) (2199023255552) := by simp only [q11EdgeS005G030082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G030082P05.a.lo = N3.frac (-1149821598555) (1099511627776) := by simp only [q11EdgeS005G030082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G030082P05.a.hi = N3.frac (-1149821598553) (1099511627776) := by simp only [q11EdgeS005G030082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G030082PE.getD 5 dflt).g.lo = q11EdgeS005G030082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G030082PE.getD 5 dflt).g.lo = N3.frac (89783267881) (274877906944) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G030082PE.getD 5 dflt).g.hi = q11EdgeS005G030082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G030082PE.getD 5 dflt).g.hi = N3.frac (179566535763) (549755813888) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G030082PE.getD 5 dflt).l.lo = q11EdgeS005G030082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G030082PE.getD 5 dflt).l.lo = N3.frac (29344283965) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G030082PE.getD 5 dflt).l.hi = q11EdgeS005G030082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G030082PE.getD 5 dflt).l.hi = N3.frac (58688567931) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G030082PE.getD 5 dflt).a.lo = q11EdgeS005G030082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G030082PE.getD 5 dflt).a.lo = N3.frac (-1149821598555) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G030082PE.getD 5 dflt).a.hi = q11EdgeS005G030082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G030082PE.getD 5 dflt).a.hi = N3.frac (-1149821598553) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-2691334120031100000 : Int) * (58688567931 : Int) * (321793617465305352386803400704 : Int) = (-4935954541514478755707940625 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) = N3.frac (-4935954541514478755707940625) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-2691334120031100000 : Int) * (29344283965 : Int) * (160896808732652676193401700352 : Int) = (-2467977270715187282228484375 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) = N3.frac (-2467977270715187282228484375) (160896808732652676193401700352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-957841378306081252181 : Int) * (-1149821598553 : Int) * (1029739575888977127637770882252800 : Int) = (1101346704764107160703861337694093 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi) = N3.frac (1101346704764107160703861337694093) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-957841378306081252181 : Int) * (-1149821598555 : Int) * (205947915177795425527554176450560 : Int) = (220269340953204568692094700039691 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo) = N3.frac (220269340953204568692094700039691) (205947915177795425527554176450560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-4935954541514478755707940625 : Int) * 1029739575888977127637770882252800 + (1101346704764107160703861337694093 : Int) * 321793617465305352386803400704) * (1029739575888977127637770882252800 : Int) = (1085551650231260828685595927694093 : Int) * 321793617465305352386803400704 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi)) = N3.frac (1085551650231260828685595927694093) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-2467977270715187282228484375 : Int) * 205947915177795425527554176450560 + (220269340953204568692094700039691 : Int) * 160896808732652676193401700352) * (205947915177795425527554176450560 : Int) = (217110330046689128970842240039691 : Int) * 160896808732652676193401700352 * 205947915177795425527554176450560 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo)) = N3.frac (217110330046689128970842240039691) (205947915177795425527554176450560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G030082P06.g.lo = N3.frac (348396112015) (1099511627776) := by simp only [q11EdgeS005G030082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G030082P06.g.hi = N3.frac (43549514003) (137438953472) := by simp only [q11EdgeS005G030082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G030082P06.l.lo = N3.frac (282220871933) (2199023255552) := by simp only [q11EdgeS005G030082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G030082P06.l.hi = N3.frac (141110435973) (1099511627776) := by simp only [q11EdgeS005G030082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G030082P06.a.lo = N3.frac (-605222827103) (549755813888) := by simp only [q11EdgeS005G030082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G030082P06.a.hi = N3.frac (-302611413551) (274877906944) := by simp only [q11EdgeS005G030082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G030082PE.getD 6 dflt).g.lo = q11EdgeS005G030082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G030082PE.getD 6 dflt).g.lo = N3.frac (348396112015) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G030082PE.getD 6 dflt).g.hi = q11EdgeS005G030082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G030082PE.getD 6 dflt).g.hi = N3.frac (43549514003) (137438953472) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G030082PE.getD 6 dflt).l.lo = q11EdgeS005G030082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G030082PE.getD 6 dflt).l.lo = N3.frac (282220871933) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G030082PE.getD 6 dflt).l.hi = q11EdgeS005G030082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G030082PE.getD 6 dflt).l.hi = N3.frac (141110435973) (1099511627776) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G030082PE.getD 6 dflt).a.lo = q11EdgeS005G030082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G030082PE.getD 6 dflt).a.lo = N3.frac (-605222827103) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G030082PE.getD 6 dflt).a.hi = q11EdgeS005G030082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G030082PE.getD 6 dflt).a.hi = N3.frac (-302611413551) (274877906944) := hBridge329.trans hBridge318
  have hInt331 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-2691334120031100000 : Int) * (141110435973 : Int) * (160896808732652676193401700352 : Int) = (-11867979094581213541211259375 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge335 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) = N3.frac (-11867979094581213541211259375) (160896808732652676193401700352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-2691334120031100000 : Int) * (282220871933 : Int) * (321793617465305352386803400704 : Int) = (-23735958188069072596159884375 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) = N3.frac (-23735958188069072596159884375) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-957841378306081252181 : Int) * (-302611413551 : Int) * (257434893972244281909442720563200 : Int) = (289853733446841393661952511704731 : Int) * 936542688476926857800 * 274877906944 := by decide +kernel
  have hBridge345 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi) = N3.frac (289853733446841393661952511704731) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-957841378306081252181 : Int) * (-605222827103 : Int) * (514869787944488563818885441126400 : Int) = (579707466894640628702211104661643 : Int) * 936542688476926857800 * 549755813888 := by decide +kernel
  have hBridge350 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo) = N3.frac (579707466894640628702211104661643) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-11867979094581213541211259375 : Int) * 257434893972244281909442720563200 + (289853733446841393661952511704731 : Int) * 160896808732652676193401700352) * (257434893972244281909442720563200 : Int) = (270864966895511451996014496704731 : Int) * 160896808732652676193401700352 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi)) = N3.frac (270864966895511451996014496704731) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-23735958188069072596159884375 : Int) * 514869787944488563818885441126400 + (579707466894640628702211104661643 : Int) * 321793617465305352386803400704) * (514869787944488563818885441126400 : Int) = (541729933793730112548355289661643 : Int) * 321793617465305352386803400704 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo)) = N3.frac (541729933793730112548355289661643) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G030082P07.g.lo = N3.frac (324181539239) (1099511627776) := by simp only [q11EdgeS005G030082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G030082P07.g.hi = N3.frac (162090769623) (549755813888) := by simp only [q11EdgeS005G030082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G030082P07.l.lo = N3.frac (490121732925) (2199023255552) := by simp only [q11EdgeS005G030082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G030082P07.l.hi = N3.frac (245060866467) (1099511627776) := by simp only [q11EdgeS005G030082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G030082P07.a.lo = N3.frac (-1260261548435) (1099511627776) := by simp only [q11EdgeS005G030082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G030082P07.a.hi = N3.frac (-1260261548433) (1099511627776) := by simp only [q11EdgeS005G030082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G030082PE.getD 7 dflt).g.lo = q11EdgeS005G030082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G030082PE.getD 7 dflt).g.lo = N3.frac (324181539239) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G030082PE.getD 7 dflt).g.hi = q11EdgeS005G030082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G030082PE.getD 7 dflt).g.hi = N3.frac (162090769623) (549755813888) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G030082PE.getD 7 dflt).l.lo = q11EdgeS005G030082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G030082PE.getD 7 dflt).l.lo = N3.frac (490121732925) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G030082PE.getD 7 dflt).l.hi = q11EdgeS005G030082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G030082PE.getD 7 dflt).l.hi = N3.frac (245060866467) (1099511627776) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G030082PE.getD 7 dflt).a.lo = q11EdgeS005G030082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G030082PE.getD 7 dflt).a.lo = N3.frac (-1260261548435) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G030082PE.getD 7 dflt).a.hi = q11EdgeS005G030082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G030082PE.getD 7 dflt).a.hi = N3.frac (-1260261548433) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-2691334120031100000 : Int) * (245060866467 : Int) * (160896808732652676193401700352 : Int) = (-20610645981469448343347615625 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge383 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) = N3.frac (-20610645981469448343347615625) (160896808732652676193401700352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-2691334120031100000 : Int) * (490121732925 : Int) * (321793617465305352386803400704 : Int) = (-41221291962181958965436484375 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) = N3.frac (-41221291962181958965436484375) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-957841378306081252181 : Int) * (-1260261548433 : Int) * (1029739575888977127637770882252800 : Int) = (1207130658577220893493938618382373 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi) = N3.frac (1207130658577220893493938618382373) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-957841378306081252181 : Int) * (-1260261548435 : Int) * (205947915177795425527554176450560 : Int) = (241426131715827315250110156177347 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo) = N3.frac (241426131715827315250110156177347) (205947915177795425527554176450560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-20610645981469448343347615625 : Int) * 1029739575888977127637770882252800 + (1207130658577220893493938618382373 : Int) * 160896808732652676193401700352) * (1029739575888977127637770882252800 : Int) = (1075222524295816424096513878382373 : Int) * 160896808732652676193401700352 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi)) = N3.frac (1075222524295816424096513878382373) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-41221291962181958965436484375 : Int) * 205947915177795425527554176450560 + (241426131715827315250110156177347 : Int) * 321793617465305352386803400704) * (205947915177795425527554176450560 : Int) = (215044504860030861512230806177347 : Int) * 321793617465305352386803400704 * 205947915177795425527554176450560 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo)) = N3.frac (215044504860030861512230806177347) (205947915177795425527554176450560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G030082P08.g.lo = N3.frac (287433510071) (1099511627776) := by simp only [q11EdgeS005G030082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G030082P08.g.hi = N3.frac (287433510075) (1099511627776) := by simp only [q11EdgeS005G030082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G030082P08.l.lo = N3.frac (683503042845) (2199023255552) := by simp only [q11EdgeS005G030082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G030082P08.l.hi = N3.frac (683503042847) (2199023255552) := by simp only [q11EdgeS005G030082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G030082P08.a.lo = N3.frac (-1301763788941) (1099511627776) := by simp only [q11EdgeS005G030082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G030082P08.a.hi = N3.frac (-1301763788939) (1099511627776) := by simp only [q11EdgeS005G030082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G030082PE.getD 8 dflt).g.lo = q11EdgeS005G030082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G030082PE.getD 8 dflt).g.lo = N3.frac (287433510071) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G030082PE.getD 8 dflt).g.hi = q11EdgeS005G030082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G030082PE.getD 8 dflt).g.hi = N3.frac (287433510075) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G030082PE.getD 8 dflt).l.lo = q11EdgeS005G030082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G030082PE.getD 8 dflt).l.lo = N3.frac (683503042845) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G030082PE.getD 8 dflt).l.hi = q11EdgeS005G030082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G030082PE.getD 8 dflt).l.hi = N3.frac (683503042847) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G030082PE.getD 8 dflt).a.lo = q11EdgeS005G030082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G030082PE.getD 8 dflt).a.lo = N3.frac (-1301763788941) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G030082PE.getD 8 dflt).a.hi = q11EdgeS005G030082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G030082PE.getD 8 dflt).a.hi = N3.frac (-1301763788939) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-2691334120031100000 : Int) * (683503042847 : Int) * (321793617465305352386803400704 : Int) = (-57485470636225312008516928125 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) = N3.frac (-57485470636225312008516928125) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-2691334120031100000 : Int) * (683503042845 : Int) * (321793617465305352386803400704 : Int) = (-57485470636057103626014984375 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) = N3.frac (-57485470636057103626014984375) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-957841378306081252181 : Int) * (-1301763788939 : Int) * (1029739575888977127637770882252800 : Int) = (1246883221826278408504332117425959 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi) = N3.frac (1246883221826278408504332117425959) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-957841378306081252181 : Int) * (-1301763788941 : Int) * (1029739575888977127637770882252800 : Int) = (1246883221828194091260944279930321 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo) = N3.frac (1246883221828194091260944279930321) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-57485470636225312008516928125 : Int) * 1029739575888977127637770882252800 + (1246883221826278408504332117425959 : Int) * 321793617465305352386803400704) * (1029739575888977127637770882252800 : Int) = (1062929715790357410077077947425959 : Int) * 321793617465305352386803400704 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi)) = N3.frac (1062929715790357410077077947425959) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-57485470636057103626014984375 : Int) * 1029739575888977127637770882252800 + (1246883221828194091260944279930321 : Int) * 321793617465305352386803400704) * (1029739575888977127637770882252800 : Int) = (1062929715792811359657696329930321 : Int) * 321793617465305352386803400704 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo)) = N3.frac (1062929715792811359657696329930321) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G030082F00.g.lo = N3.frac (-72685723885) (274877906944) := by simp only [q11EdgeS005G030082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G030082F00.g.hi = N3.frac (-145371447769) (549755813888) := by simp only [q11EdgeS005G030082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G030082F00.l.lo = N3.frac (-758822198185) (2199023255552) := by simp only [q11EdgeS005G030082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G030082F00.l.hi = N3.frac (-758822198183) (2199023255552) := by simp only [q11EdgeS005G030082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G030082F00.a.lo = N3.frac (832246180415) (1099511627776) := by simp only [q11EdgeS005G030082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G030082F00.a.hi = N3.frac (832246180417) (1099511627776) := by simp only [q11EdgeS005G030082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G030082FE.getD 0 dflt).g.lo = q11EdgeS005G030082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G030082FE.getD 0 dflt).g.lo = N3.frac (-72685723885) (274877906944) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G030082FE.getD 0 dflt).g.hi = q11EdgeS005G030082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G030082FE.getD 0 dflt).g.hi = N3.frac (-145371447769) (549755813888) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G030082FE.getD 0 dflt).l.lo = q11EdgeS005G030082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G030082FE.getD 0 dflt).l.lo = N3.frac (-758822198185) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G030082FE.getD 0 dflt).l.hi = q11EdgeS005G030082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G030082FE.getD 0 dflt).l.hi = N3.frac (-758822198183) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G030082FE.getD 0 dflt).a.lo = q11EdgeS005G030082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G030082FE.getD 0 dflt).a.lo = N3.frac (832246180415) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G030082FE.getD 0 dflt).a.hi = q11EdgeS005G030082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G030082FE.getD 0 dflt).a.hi = N3.frac (832246180417) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-2691334120031100000 : Int) * (-758822198183 : Int) * (321793617465305352386803400704 : Int) = (63820127281465914822609103125 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) = N3.frac (63820127281465914822609103125) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-2691334120031100000 : Int) * (-758822198185 : Int) * (321793617465305352386803400704 : Int) = (63820127281634123205111046875 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) = N3.frac (63820127281634123205111046875) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-957841378306081252181 : Int) * (832246180417 : Int) * (1029739575888977127637770882252800 : Int) = (-797159828540590847650889800739477 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi) = N3.frac (-797159828540590847650889800739477) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-957841378306081252181 : Int) * (832246180415 : Int) * (205947915177795425527554176450560 : Int) = (-159431965707735032978855527647023 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo) = N3.frac (-159431965707735032978855527647023) (205947915177795425527554176450560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((63820127281465914822609103125 : Int) * 1029739575888977127637770882252800 + (-797159828540590847650889800739477 : Int) * 321793617465305352386803400704) * (1029739575888977127637770882252800 : Int) = (-592935421239899920218540670739477 : Int) * 321793617465305352386803400704 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi)) = N3.frac (-592935421239899920218540670739477) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((63820127281634123205111046875 : Int) * 205947915177795425527554176450560 + (-159431965707735032978855527647023 : Int) * 321793617465305352386803400704) * (205947915177795425527554176450560 : Int) = (-118587084247489194127584457647023 : Int) * 321793617465305352386803400704 * 205947915177795425527554176450560 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo)) = N3.frac (-118587084247489194127584457647023) (205947915177795425527554176450560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G030082F01.g.lo = N3.frac (-193621840113) (1099511627776) := by simp only [q11EdgeS005G030082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G030082F01.g.hi = N3.frac (-193621840109) (1099511627776) := by simp only [q11EdgeS005G030082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G030082F01.l.lo = N3.frac (124501978861) (274877906944) := by simp only [q11EdgeS005G030082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G030082F01.l.hi = N3.frac (996015830891) (2199023255552) := by simp only [q11EdgeS005G030082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G030082F01.a.lo = N3.frac (680245896561) (549755813888) := by simp only [q11EdgeS005G030082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G030082F01.a.hi = N3.frac (340122948281) (274877906944) := by simp only [q11EdgeS005G030082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G030082FE.getD 1 dflt).g.lo = q11EdgeS005G030082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G030082FE.getD 1 dflt).g.lo = N3.frac (-193621840113) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G030082FE.getD 1 dflt).g.hi = q11EdgeS005G030082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G030082FE.getD 1 dflt).g.hi = N3.frac (-193621840109) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G030082FE.getD 1 dflt).l.lo = q11EdgeS005G030082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G030082FE.getD 1 dflt).l.lo = N3.frac (124501978861) (274877906944) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G030082FE.getD 1 dflt).l.hi = q11EdgeS005G030082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G030082FE.getD 1 dflt).l.hi = N3.frac (996015830891) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G030082FE.getD 1 dflt).a.lo = q11EdgeS005G030082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G030082FE.getD 1 dflt).a.lo = N3.frac (680245896561) (549755813888) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G030082FE.getD 1 dflt).a.hi = q11EdgeS005G030082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G030082FE.getD 1 dflt).a.hi = N3.frac (340122948281) (274877906944) := hBridge521.trans hBridge510
  have hInt523 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-2691334120031100000 : Int) * (996015830891 : Int) * (321793617465305352386803400704 : Int) = (-83769105930252324789397190625 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) = N3.frac (-83769105930252324789397190625) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-2691334120031100000 : Int) * (124501978861 : Int) * (40224202183163169048350425088 : Int) = (-10471138241250001526955534375 : Int) * 4682713442384634289 * 274877906944 := by decide +kernel
  have hBridge532 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) = N3.frac (-10471138241250001526955534375) (40224202183163169048350425088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-957841378306081252181 : Int) * (340122948281 : Int) * (257434893972244281909442720563200 : Int) = (-325783833575001029123341981450861 : Int) * 936542688476926857800 * 274877906944 := by decide +kernel
  have hBridge537 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi) = N3.frac (-325783833575001029123341981450861) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-957841378306081252181 : Int) * (680245896561 : Int) * (514869787944488563818885441126400 : Int) = (-651567667149044216868377881649541 : Int) * 936542688476926857800 * 549755813888 := by decide +kernel
  have hBridge542 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo) = N3.frac (-651567667149044216868377881649541) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-83769105930252324789397190625 : Int) * 257434893972244281909442720563200 + (-325783833575001029123341981450861 : Int) * 321793617465305352386803400704) * (257434893972244281909442720563200 : Int) = (-392799118319202888954859733950861 : Int) * 321793617465305352386803400704 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi)) = N3.frac (-392799118319202888954859733950861) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-10471138241250001526955534375 : Int) * 514869787944488563818885441126400 + (-651567667149044216868377881649541 : Int) * 40224202183163169048350425088) * (514869787944488563818885441126400 : Int) = (-785598236637044236413408721649541 : Int) * 40224202183163169048350425088 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo)) = N3.frac (-785598236637044236413408721649541) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G030082F02.g.lo = N3.frac (146766803771) (274877906944) := by simp only [q11EdgeS005G030082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G030082F02.g.hi = N3.frac (293533607545) (549755813888) := by simp only [q11EdgeS005G030082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G030082F02.l.lo = N3.frac (1024504900467) (1099511627776) := by simp only [q11EdgeS005G030082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G030082F02.l.hi = N3.frac (2049009800937) (2199023255552) := by simp only [q11EdgeS005G030082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G030082F02.a.lo = N3.frac (1502619119449) (1099511627776) := by simp only [q11EdgeS005G030082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G030082F02.a.hi = N3.frac (1502619119451) (1099511627776) := by simp only [q11EdgeS005G030082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G030082FE.getD 2 dflt).g.lo = q11EdgeS005G030082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G030082FE.getD 2 dflt).g.lo = N3.frac (146766803771) (274877906944) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G030082FE.getD 2 dflt).g.hi = q11EdgeS005G030082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G030082FE.getD 2 dflt).g.hi = N3.frac (293533607545) (549755813888) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G030082FE.getD 2 dflt).l.lo = q11EdgeS005G030082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G030082FE.getD 2 dflt).l.lo = N3.frac (1024504900467) (1099511627776) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G030082FE.getD 2 dflt).l.hi = q11EdgeS005G030082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G030082FE.getD 2 dflt).l.hi = N3.frac (2049009800937) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G030082FE.getD 2 dflt).a.lo = q11EdgeS005G030082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G030082FE.getD 2 dflt).a.lo = N3.frac (1502619119449) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G030082FE.getD 2 dflt).a.hi = q11EdgeS005G030082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G030082FE.getD 2 dflt).a.hi = N3.frac (1502619119451) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-2691334120031100000 : Int) * (2049009800937 : Int) * (321793617465305352386803400704 : Int) = (-172330312173121258601535646875 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) = N3.frac (-172330312173121258601535646875) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-2691334120031100000 : Int) * (1024504900467 : Int) * (160896808732652676193401700352 : Int) = (-86165156086434473013891365625 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge580 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) = N3.frac (-86165156086434473013891365625) (160896808732652676193401700352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-957841378306081252181 : Int) * (1502619119451 : Int) * (1029739575888977127637770882252800 : Int) = (-1439270768444015985110673693272631 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi) = N3.frac (-1439270768444015985110673693272631) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-957841378306081252181 : Int) * (1502619119449 : Int) * (1029739575888977127637770882252800 : Int) = (-1439270768442100302354061530768269 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo) = N3.frac (-1439270768442100302354061530768269) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-172330312173121258601535646875 : Int) * 1029739575888977127637770882252800 + (-1439270768444015985110673693272631 : Int) * 321793617465305352386803400704) * (1029739575888977127637770882252800 : Int) = (-1990727767398004012635587763272631 : Int) * 321793617465305352386803400704 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi)) = N3.frac (-1990727767398004012635587763272631) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-86165156086434473013891365625 : Int) * 1029739575888977127637770882252800 + (-1439270768442100302354061530768269 : Int) * 160896808732652676193401700352) * (1029739575888977127637770882252800 : Int) = (-1990727767395280929642966270768269 : Int) * 160896808732652676193401700352 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo)) = N3.frac (-1990727767395280929642966270768269) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G030082F03.g.lo = N3.frac (28145862989) (17179869184) := by simp only [q11EdgeS005G030082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G030082F03.g.hi = N3.frac (1801335231319) (1099511627776) := by simp only [q11EdgeS005G030082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G030082F03.l.lo = N3.frac (692485569593) (549755813888) := by simp only [q11EdgeS005G030082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G030082F03.l.hi = N3.frac (173121392399) (137438953472) := by simp only [q11EdgeS005G030082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G030082F03.a.lo = N3.frac (391478444149) (274877906944) := by simp only [q11EdgeS005G030082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G030082F03.a.hi = N3.frac (782956888299) (549755813888) := by simp only [q11EdgeS005G030082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G030082FE.getD 3 dflt).g.lo = q11EdgeS005G030082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G030082FE.getD 3 dflt).g.lo = N3.frac (28145862989) (17179869184) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G030082FE.getD 3 dflt).g.hi = q11EdgeS005G030082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G030082FE.getD 3 dflt).g.hi = N3.frac (1801335231319) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G030082FE.getD 3 dflt).l.lo = q11EdgeS005G030082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G030082FE.getD 3 dflt).l.lo = N3.frac (692485569593) (549755813888) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G030082FE.getD 3 dflt).l.hi = q11EdgeS005G030082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G030082FE.getD 3 dflt).l.hi = N3.frac (173121392399) (137438953472) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G030082FE.getD 3 dflt).a.lo = q11EdgeS005G030082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G030082FE.getD 3 dflt).a.lo = N3.frac (391478444149) (274877906944) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G030082FE.getD 3 dflt).a.hi = q11EdgeS005G030082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G030082FE.getD 3 dflt).a.hi = N3.frac (782956888299) (549755813888) := hBridge617.trans hBridge606
  have hInt619 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-2691334120031100000 : Int) * (173121392399 : Int) * (20112101091581584524175212544 : Int) = (-14560234695960044661987778125 : Int) * 4682713442384634289 * 137438953472 := by decide +kernel
  have hBridge623 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) = N3.frac (-14560234695960044661987778125) (20112101091581584524175212544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-2691334120031100000 : Int) * (692485569593 : Int) * (80448404366326338096700850176 : Int) = (-58240938783587866074198196875 : Int) * 4682713442384634289 * 549755813888 := by decide +kernel
  have hBridge628 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) = N3.frac (-58240938783587866074198196875) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-957841378306081252181 : Int) * (782956888299 : Int) * (514869787944488563818885441126400 : Int) = (-749948505042554660796297267130119 : Int) * 936542688476926857800 * 549755813888 := by decide +kernel
  have hBridge633 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi) = N3.frac (-749948505042554660796297267130119) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-957841378306081252181 : Int) * (391478444149 : Int) * (257434893972244281909442720563200 : Int) = (-374974252520798409708995592938969 : Int) * 936542688476926857800 * 274877906944 := by decide +kernel
  have hBridge638 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo) = N3.frac (-374974252520798409708995592938969) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-14560234695960044661987778125 : Int) * 514869787944488563818885441126400 + (-749948505042554660796297267130119 : Int) * 20112101091581584524175212544) * (514869787944488563818885441126400 : Int) = (-1122690513259131804143184387130119 : Int) * 20112101091581584524175212544 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi)) = N3.frac (-1122690513259131804143184387130119) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-58240938783587866074198196875 : Int) * 257434893972244281909442720563200 + (-374974252520798409708995592938969 : Int) * 80448404366326338096700850176) * (257434893972244281909442720563200 : Int) = (-561345256628279581146429822938969 : Int) * 80448404366326338096700850176 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo)) = N3.frac (-561345256628279581146429822938969) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G030082F04.g.lo = N3.frac (3328146369031) (1099511627776) := by simp only [q11EdgeS005G030082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G030082F04.g.hi = N3.frac (416018296131) (137438953472) := by simp only [q11EdgeS005G030082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G030082F04.l.lo = N3.frac (3315175496515) (2199023255552) := by simp only [q11EdgeS005G030082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G030082F04.l.hi = N3.frac (1657587748261) (1099511627776) := by simp only [q11EdgeS005G030082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G030082F04.a.lo = N3.frac (100093036065) (68719476736) := by simp only [q11EdgeS005G030082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G030082F04.a.hi = N3.frac (800744288521) (549755813888) := by simp only [q11EdgeS005G030082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G030082FE.getD 4 dflt).g.lo = q11EdgeS005G030082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G030082FE.getD 4 dflt).g.lo = N3.frac (3328146369031) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G030082FE.getD 4 dflt).g.hi = q11EdgeS005G030082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G030082FE.getD 4 dflt).g.hi = N3.frac (416018296131) (137438953472) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G030082FE.getD 4 dflt).l.lo = q11EdgeS005G030082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G030082FE.getD 4 dflt).l.lo = N3.frac (3315175496515) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G030082FE.getD 4 dflt).l.hi = q11EdgeS005G030082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G030082FE.getD 4 dflt).l.hi = N3.frac (1657587748261) (1099511627776) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G030082FE.getD 4 dflt).a.lo = q11EdgeS005G030082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G030082FE.getD 4 dflt).a.lo = N3.frac (100093036065) (68719476736) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G030082FE.getD 4 dflt).a.hi = q11EdgeS005G030082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G030082FE.getD 4 dflt).a.hi = N3.frac (800744288521) (549755813888) := hBridge665.trans hBridge654
  have hInt667 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-2691334120031100000 : Int) * (1657587748261 : Int) * (160896808732652676193401700352 : Int) = (-139410076995010967009091159375 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge671 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.hi) = N3.frac (-139410076995010967009091159375) (160896808732652676193401700352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-2691334120031100000 : Int) * (3315175496515 : Int) * (321793617465305352386803400704 : Int) = (-278820153989433204679425515625 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.lo) = N3.frac (-278820153989433204679425515625) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-957841378306081252181 : Int) * (800744288521 : Int) * (514869787944488563818885441126400 : Int) = (-766986012987677036445291624514301 : Int) * 936542688476926857800 * 549755813888 := by decide +kernel
  have hBridge681 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.hi) = N3.frac (-766986012987677036445291624514301) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (12871744698612214095472136028160 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-957841378306081252181 : Int) * (100093036065 : Int) * (12871744698612214095472136028160 : Int) = (-19174650324667979876674638581553 : Int) * 936542688476926857800 * 68719476736 := by decide +kernel
  have hBridge686 : (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.lo) = N3.frac (-19174650324667979876674638581553) (12871744698612214095472136028160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-139410076995010967009091159375 : Int) * 514869787944488563818885441126400 + (-766986012987677036445291624514301 : Int) * 160896808732652676193401700352) * (514869787944488563818885441126400 : Int) = (-1213098259371712130874383334514301 : Int) * 160896808732652676193401700352 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.hi)) = N3.frac (-1213098259371712130874383334514301) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (12871744698612214095472136028160 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (12871744698612214095472136028160 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-278820153989433204679425515625 : Int) * 12871744698612214095472136028160 + (-19174650324667979876674638581553 : Int) * 321793617465305352386803400704) * (12871744698612214095472136028160 : Int) = (-30327456484245308063851659206553 : Int) * 321793617465305352386803400704 * 12871744698612214095472136028160 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.lo)) = N3.frac (-30327456484245308063851659206553) (12871744698612214095472136028160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G030082E0.g.lo = N3.frac (10006057551) (1099511627776) := by simp only [q11EdgeS005G030082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G030082E0.g.hi = N3.frac (10006057553) (1099511627776) := by simp only [q11EdgeS005G030082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G030082E0.l.lo = N3.frac (-91206238339) (137438953472) := by simp only [q11EdgeS005G030082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G030082E0.l.hi = N3.frac (-729649906711) (1099511627776) := by simp only [q11EdgeS005G030082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G030082E0.a.lo = N3.frac (-29271727009) (1099511627776) := by simp only [q11EdgeS005G030082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G030082E0.a.hi = N3.frac (-29271727007) (1099511627776) := by simp only [q11EdgeS005G030082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-2691334120031100000 : Int) * (-729649906711 : Int) * (160896808732652676193401700352 : Int) = (61366615300275730981834753125 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge707 : (q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) = N3.frac (61366615300275730981834753125) (160896808732652676193401700352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-2691334120031100000 : Int) * (-91206238339 : Int) * (20112101091581584524175212544 : Int) = (7670826912544979396635715625 : Int) * 4682713442384634289 * 137438953472 := by decide +kernel
  have hBridge712 : (q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) = N3.frac (7670826912544979396635715625) (20112101091581584524175212544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-957841378306081252181 : Int) * (-29271727007 : Int) * (1029739575888977127637770882252800 : Int) = (28037671341784222501802955352267 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi) = N3.frac (28037671341784222501802955352267) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-957841378306081252181 : Int) * (-29271727009 : Int) * (1029739575888977127637770882252800 : Int) = (28037671343699905258415117856629 : Int) * 936542688476926857800 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo) = N3.frac (28037671343699905258415117856629) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (160896808732652676193401700352 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((61366615300275730981834753125 : Int) * 1029739575888977127637770882252800 + (28037671341784222501802955352267 : Int) * 160896808732652676193401700352) * (1029739575888977127637770882252800 : Int) = (420784009263548900785545375352267 : Int) * 160896808732652676193401700352 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)) = N3.frac (420784009263548900785545375352267) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((7670826912544979396635715625 : Int) * 1029739575888977127637770882252800 + (28037671343699905258415117856629 : Int) * 20112101091581584524175212544) * (1029739575888977127637770882252800 : Int) = (420784009266002850366163757856629 : Int) * 20112101091581584524175212544 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)) = N3.frac (420784009266002850366163757856629) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G030082E2.g.lo = N3.frac (-38315449151) (274877906944) := by simp only [q11EdgeS005G030082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G030082E2.g.hi = N3.frac (-19157724575) (137438953472) := by simp only [q11EdgeS005G030082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G030082E2.l.lo = N3.frac (1608878185263) (2199023255552) := by simp only [q11EdgeS005G030082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G030082E2.l.hi = N3.frac (1608878185265) (2199023255552) := by simp only [q11EdgeS005G030082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G030082E2.a.lo = N3.frac (-362978188573) (274877906944) := by simp only [q11EdgeS005G030082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G030082E2.a.hi = N3.frac (-725956377145) (549755813888) := by simp only [q11EdgeS005G030082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-2691334120031100000 : Int) * (1608878185265 : Int) * (321793617465305352386803400704 : Int) = (-135313398593044120417554421875 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.hi) = N3.frac (-135313398593044120417554421875) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-2691334120031100000 : Int) * (1608878185263 : Int) * (321793617465305352386803400704 : Int) = (-135313398592875912035052478125 : Int) * 4682713442384634289 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.lo) = N3.frac (-135313398592875912035052478125) (321793617465305352386803400704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (102973957588897712763777088225280 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-957841378306081252181 : Int) * (-725956377145 : Int) * (102973957588897712763777088225280 : Int) = (139070211374931228551064777960649 : Int) * 936542688476926857800 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.hi) = N3.frac (139070211374931228551064777960649) (102973957588897712763777088225280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (936542688476926857800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-957841378306081252181 : Int) * (-362978188573 : Int) * (257434893972244281909442720563200 : Int) = (347675528437806992066814985527713 : Int) * 936542688476926857800 * 274877906944 := by decide +kernel
  have hBridge758 : (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.lo) = N3.frac (347675528437806992066814985527713) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (102973957588897712763777088225280 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (102973957588897712763777088225280 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-135313398593044120417554421875 : Int) * 102973957588897712763777088225280 + (139070211374931228551064777960649 : Int) * 321793617465305352386803400704) * (102973957588897712763777088225280 : Int) = (95769923825157110017447362960649 : Int) * 321793617465305352386803400704 * 102973957588897712763777088225280 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.hi)) = N3.frac (95769923825157110017447362960649) (102973957588897712763777088225280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (321793617465305352386803400704 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-135313398592875912035052478125 : Int) * 257434893972244281909442720563200 + (347675528437806992066814985527713 : Int) * 321793617465305352386803400704) * (257434893972244281909442720563200 : Int) = (239424809563506262438773003027713 : Int) * 321793617465305352386803400704 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.lo)) = N3.frac (239424809563506262438773003027713) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (32179361746530535238680340070400 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((411283785617514686002394151264971 : Int) * 514869787944488563818885441126400 - (470282273935817365063692144099099 : Int) * 514869787944488563818885441126400) * (32179361746530535238680340070400 : Int) = (-3687405519893917441331124552133 : Int) * 514869787944488563818885441126400 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))) = N3.frac (-3687405519893917441331124552133) (32179361746530535238680340070400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (16089680873265267619340170035200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((12852618314635282048246831172411 : Int) * 257434893972244281909442720563200 - (235141136967295195136691476423459 : Int) * 16089680873265267619340170035200) * (257434893972244281909442720563200 : Int) = (-29499243933130682364742177664883 : Int) * 16089680873265267619340170035200 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))) = N3.frac (-29499243933130682364742177664883) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (32179361746530535238680340070400 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (3016815163737237678626281881600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-3687405519893917441331124552133 : Int) * (3016815163737237678626281881600000000000000 : Int) = (-25811838639257422089317871864931 : Int) * 93750000000 * 32179361746530535238680340070400 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)))) = N3.frac (-25811838639257422089317871864931) (3016815163737237678626281881600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (8044840436632633809670085017600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-29499243933130682364742177664883 : Int) * (8044840436632633809670085017600000000000000 : Int) = (-68831569177304925517731747884727 : Int) * 93750000000 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)))) = N3.frac (-68831569177304925517731747884727) (8044840436632633809670085017600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (3016815163737237678626281881600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (3016815163737237678626281881600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 3016815163737237678626281881600000000000000 + (-25811838639257422089317871864931 : Int) * 1) * (3016815163737237678626281881600000000000000 : Int) = (-25811838639257422089317871864931 : Int) * 1 * 3016815163737237678626281881600000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) = N3.frac (-25811838639257422089317871864931) (3016815163737237678626281881600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (8044840436632633809670085017600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (8044840436632633809670085017600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 8044840436632633809670085017600000000000000 + (-68831569177304925517731747884727 : Int) * 1) * (8044840436632633809670085017600000000000000 : Int) = (-68831569177304925517731747884727 : Int) * 1 * 8044840436632633809670085017600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) = N3.frac (-68831569177304925517731747884727) (8044840436632633809670085017600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (20594791517779542552755417645056 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((235141136967295195136691476423459 : Int) * 20594791517779542552755417645056 - (20289979033942957760418265172795 : Int) * 257434893972244281909442720563200) * (514869787944488563818885441126400 : Int) = (-36967201913983553737073676472957 : Int) * 257434893972244281909442720563200 * 20594791517779542552755417645056 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))) = N3.frac (-36967201913983553737073676472957) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((470282273935817365063692144099099 : Int) * 1029739575888977127637770882252800 - (1014498951693736097061988794883207 : Int) * 514869787944488563818885441126400) * (1029739575888977127637770882252800 : Int) = (-73934403822101366934604506685009 : Int) * 514869787944488563818885441126400 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))) = N3.frac (-73934403822101366934604506685009) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-36967201913983553737073676472957 : Int) * (1 : Int) = (0 : Int) * 1 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-73934403822101366934604506685009 : Int) * (1 : Int) = (0 : Int) * 1 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (3016815163737237678626281881600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (3016815163737237678626281881600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-25811838639257422089317871864931 : Int) * 1 + (0 : Int) * 3016815163737237678626281881600000000000000) * (3016815163737237678626281881600000000000000 : Int) = (-25811838639257422089317871864931 : Int) * 3016815163737237678626281881600000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))))) = N3.frac (-25811838639257422089317871864931) (3016815163737237678626281881600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (8044840436632633809670085017600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (8044840436632633809670085017600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-68831569177304925517731747884727 : Int) * 1 + (0 : Int) * 8044840436632633809670085017600000000000000) * (8044840436632633809670085017600000000000000 : Int) = (-68831569177304925517731747884727 : Int) * 8044840436632633809670085017600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))))) = N3.frac (-68831569177304925517731747884727) (8044840436632633809670085017600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (41189583035559085105510835290112 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((1014498951693736097061988794883207 : Int) * 41189583035559085105510835290112 - (42281496978815479677868664890587 : Int) * 1029739575888977127637770882252800) * (257434893972244281909442720563200 : Int) = (-10634618194162723721181956845367 : Int) * 1029739575888977127637770882252800 * 41189583035559085105510835290112 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo))) = N3.frac (-10634618194162723721181956845367) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (20594791517779542552755417645056 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((20289979033942957760418265172795 : Int) * 1029739575888977127637770882252800 - (1057037423718934756761443109760313 : Int) * 20594791517779542552755417645056) * (1029739575888977127637770882252800 : Int) = (-42538472021786868740529851120563 : Int) * 20594791517779542552755417645056 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi))) = N3.frac (-42538472021786868740529851120563) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (3861523409583664228641640808448000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-10634618194162723721181956845367 : Int) * (3861523409583664228641640808448000000000000 : Int) = (-45815065140539998162735416836301726779851 : Int) * 15000000000 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)))) = N3.frac (-45815065140539998162735416836301726779851) (3861523409583664228641640808448000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (15446093638334656914566563233792000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-42538472021786868740529851120563 : Int) * (15446093638334656914566563233792000000000000 : Int) = (-183260257310125561454366886145656517180439 : Int) * 15000000000 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)))) = N3.frac (-183260257310125561454366886145656517180439) (15446093638334656914566563233792000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (3016815163737237678626281881600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (3861523409583664228641640808448000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (32179361746530535238680340070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-25811838639257422089317871864931 : Int) * 3861523409583664228641640808448000000000000 + (-45815065140539998162735416836301726779851 : Int) * 3016815163737237678626281881600000000000000) * (32179361746530535238680340070400000000000000 : Int) = (-381792209779826263508207642588571689724689 : Int) * 3016815163737237678626281881600000000000000 * 3861523409583664228641640808448000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo))))) = N3.frac (-381792209779826263508207642588571689724689) (32179361746530535238680340070400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (8044840436632633809670085017600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (15446093638334656914566563233792000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (386152340958366422864164080844800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-68831569177304925517731747884727 : Int) * 15446093638334656914566563233792000000000000 + (-183260257310125561454366886145656517180439 : Int) * 8044840436632633809670085017600000000000000) * (386152340958366422864164080844800000000000000 : Int) = (-4581506436057054356869808578492536827977871 : Int) * 8044840436632633809670085017600000000000000 * 15446093638334656914566563233792000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi))))) = N3.frac (-4581506436057054356869808578492536827977871) (386152340958366422864164080844800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((1057037423718934756761443109760313 : Int) * 1029739575888977127637770882252800 - (1078339092599772229468560827355989 : Int) * 1029739575888977127637770882252800) * (257434893972244281909442720563200 : Int) = (-5325417220209368176779429398919 : Int) * 1029739575888977127637770882252800 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo))) = N3.frac (-5325417220209368176779429398919) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (41189583035559085105510835290112 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (128717446986122140954721360281600 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((42281496978815479677868664890587 : Int) * 1029739575888977127637770882252800 - (1078339092597318279887942444851627 : Int) * 41189583035559085105510835290112) * (128717446986122140954721360281600 : Int) = (-2662708515866410992653227823369 : Int) * 41189583035559085105510835290112 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi))) = N3.frac (-2662708515866410992653227823369) (128717446986122140954721360281600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (32179361746530535238680340070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-5325417220209368176779429398919 : Int) * (32179361746530535238680340070400000000000000 : Int) = (-367345743518653219560216598114252182724717 : Int) * 375000000000 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)))) = N3.frac (-367345743518653219560216598114252182724717) (32179361746530535238680340070400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (128717446986122140954721360281600 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (48269042619795802858020510105600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-2662708515866410992653227823369 : Int) * (48269042619795802858020510105600000000000000 : Int) = (-551018595776393155401070743186243341008201 : Int) * 375000000000 * 128717446986122140954721360281600 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)))) = N3.frac (-551018595776393155401070743186243341008201) (48269042619795802858020510105600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (32179361746530535238680340070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (32179361746530535238680340070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (16089680873265267619340170035200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-381792209779826263508207642588571689724689 : Int) * 32179361746530535238680340070400000000000000 + (-367345743518653219560216598114252182724717 : Int) * 32179361746530535238680340070400000000000000) * (16089680873265267619340170035200000000000000 : Int) = (-374568976649239741534212120351411936224703 : Int) * 32179361746530535238680340070400000000000000 * 32179361746530535238680340070400000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo))))) = N3.frac (-374568976649239741534212120351411936224703) (16089680873265267619340170035200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (386152340958366422864164080844800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (48269042619795802858020510105600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (386152340958366422864164080844800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-4581506436057054356869808578492536827977871 : Int) * 48269042619795802858020510105600000000000000 + (-551018595776393155401070743186243341008201 : Int) * 386152340958366422864164080844800000000000000) * (386152340958366422864164080844800000000000000 : Int) = (-8989655202268199600078374523982483556043479 : Int) * 386152340958366422864164080844800000000000000 * 48269042619795802858020510105600000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi))))) = N3.frac (-8989655202268199600078374523982483556043479) (386152340958366422864164080844800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((1078339092597318279887942444851627 : Int) * 205947915177795425527554176450560 - (217110330046689128970842240039691 : Int) * 1029739575888977127637770882252800) * (257434893972244281909442720563200 : Int) = (-1803139409031841241567188836707 : Int) * 1029739575888977127637770882252800 * 205947915177795425527554176450560 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo))) = N3.frac (-1803139409031841241567188836707) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (128717446986122140954721360281600 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((1078339092599772229468560827355989 : Int) * 1029739575888977127637770882252800 - (1085551650231260828685595927694093 : Int) * 1029739575888977127637770882252800) * (128717446986122140954721360281600 : Int) = (-901569703936074902129387542263 : Int) * 1029739575888977127637770882252800 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi))) = N3.frac (-901569703936074902129387542263) (128717446986122140954721360281600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (1930761704791832114320820404224000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-1803139409031841241567188836707 : Int) * (1930761704791832114320820404224000000000000 : Int) = (-9407129466717750759730193429510922004759 : Int) * 7500000000 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo)))) = N3.frac (-9407129466717750759730193429510922004759) (1930761704791832114320820404224000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (128717446986122140954721360281600 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (321793617465305352386803400704000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-901569703936074902129387542263 : Int) * (321793617465305352386803400704000000000000 : Int) = (-1567854910111257217706861543149817234377 : Int) * 7500000000 * 128717446986122140954721360281600 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi)))) = N3.frac (-1567854910111257217706861543149817234377) (321793617465305352386803400704000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (16089680873265267619340170035200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (1930761704791832114320820404224000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (12067260654948950714505127526400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-374568976649239741534212120351411936224703 : Int) * 1930761704791832114320820404224000000000000 + (-9407129466717750759730193429510922004759 : Int) * 16089680873265267619340170035200000000000000) * (12067260654948950714505127526400000000000000 : Int) = (-339721291653915748398972799198002214698271 : Int) * 16089680873265267619340170035200000000000000 * 1930761704791832114320820404224000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo))))) = N3.frac (-339721291653915748398972799198002214698271) (12067260654948950714505127526400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (386152340958366422864164080844800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (321793617465305352386803400704000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (386152340958366422864164080844800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-8989655202268199600078374523982483556043479 : Int) * 321793617465305352386803400704000000000000 + (-1567854910111257217706861543149817234377 : Int) * 386152340958366422864164080844800000000000000) * (386152340958366422864164080844800000000000000 : Int) = (-10871081094401708261326608375762264237295879 : Int) * 386152340958366422864164080844800000000000000 * 321793617465305352386803400704000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi))))) = N3.frac (-10871081094401708261326608375762264237295879) (386152340958366422864164080844800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((1085551650231260828685595927694093 : Int) * 514869787944488563818885441126400 - (541729933793730112548355289661643 : Int) * 1029739575888977127637770882252800) * (1029739575888977127637770882252800 : Int) = (2091782643800603588885348370807 : Int) * 1029739575888977127637770882252800 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo))) = N3.frac (2091782643800603588885348370807) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((217110330046689128970842240039691 : Int) * 257434893972244281909442720563200 - (270864966895511451996014496704731 : Int) * 205947915177795425527554176450560) * (1029739575888977127637770882252800 : Int) = (2091782651399836870153213379531 : Int) * 205947915177795425527554176450560 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi))) = N3.frac (2091782651399836870153213379531) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (32179361746530535238680340070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (2091782643800603588885348370807 : Int) * (32179361746530535238680340070400000000000000 : Int) = (56070025656317208359287572739134006201839 : Int) * 93750000000 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo)))) = N3.frac (56070025656317208359287572739134006201839) (32179361746530535238680340070400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (96538085239591605716041020211200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (2091782651399836870153213379531 : Int) * (96538085239591605716041020211200000000000000 : Int) = (168210077580041701255459856155541189761961 : Int) * 93750000000 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi)))) = N3.frac (168210077580041701255459856155541189761961) (96538085239591605716041020211200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (12067260654948950714505127526400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (32179361746530535238680340070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (96538085239591605716041020211200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-339721291653915748398972799198002214698271 : Int) * 32179361746530535238680340070400000000000000 + (56070025656317208359287572739134006201839 : Int) * 12067260654948950714505127526400000000000000) * (96538085239591605716041020211200000000000000 : Int) = (-2549560256262374362113919675366615698980651 : Int) * 12067260654948950714505127526400000000000000 * 32179361746530535238680340070400000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo))))) = N3.frac (-2549560256262374362113919675366615698980651) (96538085239591605716041020211200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (386152340958366422864164080844800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (96538085239591605716041020211200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (77230468191673284572832816168960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-10871081094401708261326608375762264237295879 : Int) * 96538085239591605716041020211200000000000000 + (168210077580041701255459856155541189761961 : Int) * 386152340958366422864164080844800000000000000) * (77230468191673284572832816168960000000000000 : Int) = (-2039648156816308291260953790228019895649607 : Int) * 386152340958366422864164080844800000000000000 * 96538085239591605716041020211200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi))))) = N3.frac (-2039648156816308291260953790228019895649607) (77230468191673284572832816168960000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((270864966895511451996014496704731 : Int) * 205947915177795425527554176450560 - (215044504860030861512230806177347 : Int) * 257434893972244281909442720563200) * (1029739575888977127637770882252800 : Int) = (8237343281891500422903955932189 : Int) * 257434893972244281909442720563200 * 205947915177795425527554176450560 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo))) = N3.frac (8237343281891500422903955932189) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((541729933793730112548355289661643 : Int) * 1029739575888977127637770882252800 - (1075222524295816424096513878382373 : Int) * 514869787944488563818885441126400) * (1029739575888977127637770882252800 : Int) = (8237343291643801000196700940913 : Int) * 514869787944488563818885441126400 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi))) = N3.frac (8237343291643801000196700940913) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (32179361746530535238680340070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (8237343281891500422903955932189 : Int) * (32179361746530535238680340070400000000000000 : Int) = (257416977556363607121784789406604931355937 : Int) * 93750000000 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo)))) = N3.frac (257416977556363607121784789406604931355937) (32179361746530535238680340070400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (96538085239591605716041020211200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (8237343291643801000196700940913 : Int) * (96538085239591605716041020211200000000000000 : Int) = (772250933583369000476796912210397049059087 : Int) * 93750000000 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi)))) = N3.frac (772250933583369000476796912210397049059087) (96538085239591605716041020211200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (96538085239591605716041020211200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (32179361746530535238680340070400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (2413452130989790142901025505280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-2549560256262374362113919675366615698980651 : Int) * 32179361746530535238680340070400000000000000 + (257416977556363607121784789406604931355937 : Int) * 96538085239591605716041020211200000000000000) * (2413452130989790142901025505280000000000000 : Int) = (-44432733089832088518714132678670022622821 : Int) * 96538085239591605716041020211200000000000000 * 32179361746530535238680340070400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo))))) = N3.frac (-44432733089832088518714132678670022622821) (2413452130989790142901025505280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (77230468191673284572832816168960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (96538085239591605716041020211200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (386152340958366422864164080844800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-2039648156816308291260953790228019895649607 : Int) * 96538085239591605716041020211200000000000000 + (772250933583369000476796912210397049059087 : Int) * 77230468191673284572832816168960000000000000) * (386152340958366422864164080844800000000000000 : Int) = (-7109237049748065454397581302298511282011687 : Int) * 77230468191673284572832816168960000000000000 * 96538085239591605716041020211200000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi))))) = N3.frac (-7109237049748065454397581302298511282011687) (386152340958366422864164080844800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((1075222524295816424096513878382373 : Int) * 1029739575888977127637770882252800 - (1062929715792811359657696329930321 : Int) * 1029739575888977127637770882252800) * (257434893972244281909442720563200 : Int) = (3073202125751266109704387113013 : Int) * 1029739575888977127637770882252800 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))) = N3.frac (3073202125751266109704387113013) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (128717446986122140954721360281600 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((215044504860030861512230806177347 : Int) * 1029739575888977127637770882252800 - (1062929715790357410077077947425959 : Int) * 205947915177795425527554176450560) * (128717446986122140954721360281600 : Int) = (1536601063724612185509510432597 : Int) * 205947915177795425527554176450560 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))) = N3.frac (1536601063724612185509510432597) (128717446986122140954721360281600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (24134521309897901429010255052800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (3073202125751266109704387113013 : Int) * (24134521309897901429010255052800000000000000 : Int) = (288112699286107995659035025735264362886987 : Int) * 93750000000 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo)))) = N3.frac (288112699286107995659035025735264362886987) (24134521309897901429010255052800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (128717446986122140954721360281600 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (4022420218316316904835042508800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (1536601063724612185509510432597 : Int) * (4022420218316316904835042508800000000000000 : Int) = (48018783240881930442597330290153079855801 : Int) * 93750000000 * 128717446986122140954721360281600 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi)))) = N3.frac (48018783240881930442597330290153079855801) (4022420218316316904835042508800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (2413452130989790142901025505280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (24134521309897901429010255052800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (8044840436632633809670085017600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-44432733089832088518714132678670022622821 : Int) * 24134521309897901429010255052800000000000000 + (288112699286107995659035025735264362886987 : Int) * 2413452130989790142901025505280000000000000) * (8044840436632633809670085017600000000000000 : Int) = (-52071543870737629842702100350478621113741 : Int) * 2413452130989790142901025505280000000000000 * 24134521309897901429010255052800000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))))) = N3.frac (-52071543870737629842702100350478621113741) (8044840436632633809670085017600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (386152340958366422864164080844800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (4022420218316316904835042508800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (386152340958366422864164080844800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-7109237049748065454397581302298511282011687 : Int) * 4022420218316316904835042508800000000000000 + (48018783240881930442597330290153079855801 : Int) * 386152340958366422864164080844800000000000000) * (386152340958366422864164080844800000000000000 : Int) = (-2499433858623400131908237594443815615854791 : Int) * 386152340958366422864164080844800000000000000 * 4022420218316316904835042508800000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))))) = N3.frac (-2499433858623400131908237594443815615854791) (386152340958366422864164080844800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-392799118319202888954859733950861 : Int) * 205947915177795425527554176450560 - (-118587084247489194127584457647023 : Int) * 257434893972244281909442720563200) * (1029739575888977127637770882252800 : Int) = (-978261052039365585181516647568329 : Int) * 257434893972244281909442720563200 * 205947915177795425527554176450560 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo))) = N3.frac (-978261052039365585181516647568329) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-785598236637044236413408721649541 : Int) * 1029739575888977127637770882252800 - (-592935421239899920218540670739477 : Int) * 514869787944488563818885441126400) * (205947915177795425527554176450560 : Int) = (-195652210406837710521655354511921 : Int) * 514869787944488563818885441126400 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi))) = N3.frac (-195652210406837710521655354511921) (205947915177795425527554176450560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (64358723493061070477360680140800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-978261052039365585181516647568329 : Int) * (64358723493061070477360680140800000000000000 : Int) = (-47579076524121190280856671940319214617869413 : Int) * 187500000000 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo)))) = N3.frac (-47579076524121190280856671940319214617869413) (64358723493061070477360680140800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (38615234095836642286416408084480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-195652210406837710521655354511921 : Int) * (38615234095836642286416408084480000000000000 : Int) = (-28547445914321638893592313175858898276869511 : Int) * 187500000000 * 205947915177795425527554176450560 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi)))) = N3.frac (-28547445914321638893592313175858898276869511) (38615234095836642286416408084480000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (64358723493061070477360680140800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (64358723493061070477360680140800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 64358723493061070477360680140800000000000000 + (-47579076524121190280856671940319214617869413 : Int) * 1) * (64358723493061070477360680140800000000000000 : Int) = (-47579076524121190280856671940319214617869413 : Int) * 1 * 64358723493061070477360680140800000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo))))) = N3.frac (-47579076524121190280856671940319214617869413) (64358723493061070477360680140800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (38615234095836642286416408084480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (38615234095836642286416408084480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 38615234095836642286416408084480000000000000 + (-28547445914321638893592313175858898276869511 : Int) * 1) * (38615234095836642286416408084480000000000000 : Int) = (-28547445914321638893592313175858898276869511 : Int) * 1 * 38615234095836642286416408084480000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi))))) = N3.frac (-28547445914321638893592313175858898276869511) (38615234095836642286416408084480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-1990727767398004012635587763272631 : Int) * 514869787944488563818885441126400 - (-785598236637044236413408721649541 : Int) * 1029739575888977127637770882252800) * (1029739575888977127637770882252800 : Int) = (-419531294123915539808770319973549 : Int) * 1029739575888977127637770882252800 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo))) = N3.frac (-419531294123915539808770319973549) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (41189583035559085105510835290112 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-1990727767395280929642966270768269 : Int) * 257434893972244281909442720563200 - (-392799118319202888954859733950861 : Int) * 1029739575888977127637770882252800) * (41189583035559085105510835290112 : Int) = (-16781251764738774952941093398593 : Int) * 1029739575888977127637770882252800 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi))) = N3.frac (-16781251764738774952941093398593) (41189583035559085105510835290112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (102973957588897712763777088225280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-419531294123915539808770319973549 : Int) * (102973957588897712763777088225280000000000000 : Int) = (-9118913691105949308359476362426060871538323 : Int) * 300000000000 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo)))) = N3.frac (-9118913691105949308359476362426060871538323) (102973957588897712763777088225280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (41189583035559085105510835290112 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (12356874910667725531653250587033600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-16781251764738774952941093398593 : Int) * (12356874910667725531653250587033600000000000 : Int) = (-1094269642918508602187542324828805595713533 : Int) * 300000000000 * 41189583035559085105510835290112 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi)))) = N3.frac (-1094269642918508602187542324828805595713533) (12356874910667725531653250587033600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (64358723493061070477360680140800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (102973957588897712763777088225280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (514869787944488563818885441126400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-47579076524121190280856671940319214617869413 : Int) * 102973957588897712763777088225280000000000000 + (-9118913691105949308359476362426060871538323 : Int) * 64358723493061070477360680140800000000000000) * (514869787944488563818885441126400000000000000 : Int) = (-426227180648499268788650757334684021300646919 : Int) * 64358723493061070477360680140800000000000000 * 102973957588897712763777088225280000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo))))) = N3.frac (-426227180648499268788650757334684021300646919) (514869787944488563818885441126400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (38615234095836642286416408084480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (12356874910667725531653250587033600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (102973957588897712763777088225280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-28547445914321638893592313175858898276869511 : Int) * 12356874910667725531653250587033600000000000 + (-1094269642918508602187542324828805595713533 : Int) * 38615234095836642286416408084480000000000000) * (102973957588897712763777088225280000000000000 : Int) = (-85245436129178608734475687842530442035931471 : Int) * 38615234095836642286416408084480000000000000 * 12356874910667725531653250587033600000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi))))) = N3.frac (-85245436129178608734475687842530442035931471) (102973957588897712763777088225280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-1122690513259131804143184387130119 : Int) * 1029739575888977127637770882252800 - (-1990727767395280929642966270768269 : Int) * 514869787944488563818885441126400) * (1029739575888977127637770882252800 : Int) = (-254653259122982678643402503491969 : Int) * 514869787944488563818885441126400 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo))) = N3.frac (-254653259122982678643402503491969) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-561345256628279581146429822938969 : Int) * 1029739575888977127637770882252800 - (-1990727767398004012635587763272631 : Int) * 257434893972244281909442720563200) * (205947915177795425527554176450560 : Int) = (-50930651823022862390026305696649 : Int) * 257434893972244281909442720563200 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi))) = N3.frac (-50930651823022862390026305696649) (205947915177795425527554176450560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (514869787944488563818885441126400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-254653259122982678643402503491969 : Int) * (514869787944488563818885441126400000000000000 : Int) = (-567667592856021905049740426893295028251741 : Int) * 500000000000 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo)))) = N3.frac (-567667592856021905049740426893295028251741) (514869787944488563818885441126400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (102973957588897712763777088225280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-50930651823022862390026305696649 : Int) * (102973957588897712763777088225280000000000000 : Int) = (-113533518567696382097340007805738679848261 : Int) * 500000000000 * 205947915177795425527554176450560 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi)))) = N3.frac (-113533518567696382097340007805738679848261) (102973957588897712763777088225280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (514869787944488563818885441126400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (514869787944488563818885441126400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (25743489397224428190944272056320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-426227180648499268788650757334684021300646919 : Int) * 514869787944488563818885441126400000000000000 + (-567667592856021905049740426893295028251741 : Int) * 514869787944488563818885441126400000000000000) * (25743489397224428190944272056320000000000000 : Int) = (-21339742412067764534685024888078865816444933 : Int) * 514869787944488563818885441126400000000000000 * 514869787944488563818885441126400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo))))) = N3.frac (-21339742412067764534685024888078865816444933) (25743489397224428190944272056320000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (102973957588897712763777088225280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (102973957588897712763777088225280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (25743489397224428190944272056320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-85245436129178608734475687842530442035931471 : Int) * 102973957588897712763777088225280000000000000 + (-113533518567696382097340007805738679848261 : Int) * 102973957588897712763777088225280000000000000) * (25743489397224428190944272056320000000000000 : Int) = (-21339742411936576279143256962584045178944933 : Int) * 102973957588897712763777088225280000000000000 * 102973957588897712763777088225280000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi))))) = N3.frac (-21339742411936576279143256962584045178944933) (25743489397224428190944272056320000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-1213098259371712130874383334514301 : Int) * 257434893972244281909442720563200 - (-561345256628279581146429822938969 : Int) * 514869787944488563818885441126400) * (514869787944488563818885441126400 : Int) = (-90407746115152968581523688636363 : Int) * 514869787944488563818885441126400 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo))) = N3.frac (-90407746115152968581523688636363) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (12871744698612214095472136028160 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-30327456484245308063851659206553 : Int) * 514869787944488563818885441126400 - (-1122690513259131804143184387130119 : Int) * 12871744698612214095472136028160) * (514869787944488563818885441126400 : Int) = (-90407746110680518410881981132001 : Int) * 12871744698612214095472136028160 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi))) = N3.frac (-90407746110680518410881981132001) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-90407746115152968581523688636363 : Int) * (1 : Int) = (0 : Int) * 1 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-90407746110680518410881981132001 : Int) * (1 : Int) = (0 : Int) * 1 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (25743489397224428190944272056320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (25743489397224428190944272056320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-21339742412067764534685024888078865816444933 : Int) * 1 + (0 : Int) * 25743489397224428190944272056320000000000000) * (25743489397224428190944272056320000000000000 : Int) = (-21339742412067764534685024888078865816444933 : Int) * 25743489397224428190944272056320000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo))))) = N3.frac (-21339742412067764534685024888078865816444933) (25743489397224428190944272056320000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (25743489397224428190944272056320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (25743489397224428190944272056320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-21339742411936576279143256962584045178944933 : Int) * 1 + (0 : Int) * 25743489397224428190944272056320000000000000) * (25743489397224428190944272056320000000000000 : Int) = (-21339742411936576279143256962584045178944933 : Int) * 25743489397224428190944272056320000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi))))) = N3.frac (-21339742411936576279143256962584045178944933) (25743489397224428190944272056320000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((411283785617514686002394151264971 : Int) * 1029739575888977127637770882252800 - (1062929715792811359657696329930321 : Int) * 514869787944488563818885441126400) * (1029739575888977127637770882252800 : Int) = (-240362144557781987652908027400379 : Int) * 514869787944488563818885441126400 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))) = N3.frac (-240362144557781987652908027400379) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (16089680873265267619340170035200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((12852618314635282048246831172411 : Int) * 1029739575888977127637770882252800 - (1062929715790357410077077947425959 : Int) * 16089680873265267619340170035200) * (205947915177795425527554176450560 : Int) = (-48072428730739871797856150478331 : Int) * 16089680873265267619340170035200 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))) = N3.frac (-48072428730739871797856150478331) (205947915177795425527554176450560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((420784009263548900785545375352267 : Int) * 257434893972244281909442720563200 - (239424809563506262438773003027713 : Int) * 1029739575888977127637770882252800) * (205947915177795425527554176450560 : Int) = (-107383045798095229793909327351717 : Int) * 1029739575888977127637770882252800 * 257434893972244281909442720563200 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.lo))) = N3.frac (-107383045798095229793909327351717) (205947915177795425527554176450560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (102973957588897712763777088225280 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((420784009266002850366163757856629 : Int) * 102973957588897712763777088225280 - (95769923825157110017447362960649 : Int) * 1029739575888977127637770882252800) * (1029739575888977127637770882252800 : Int) = (-536915228985568249808309871749861 : Int) * 1029739575888977127637770882252800 * 102973957588897712763777088225280 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.hi))) = N3.frac (-536915228985568249808309871749861) (1029739575888977127637770882252800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-240362144557781987652908027400379 : Int) * 205947915177795425527554176450560 + (-107383045798095229793909327351717 : Int) * 1029739575888977127637770882252800) * (257434893972244281909442720563200 : Int) = (-194319343387064534155613666039741 : Int) * 1029739575888977127637770882252800 * 205947915177795425527554176450560 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.lo)))) = N3.frac (-194319343387064534155613666039741) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-48072428730739871797856150478331 : Int) * 1029739575888977127637770882252800 + (-536915228985568249808309871749861 : Int) * 205947915177795425527554176450560) * (257434893972244281909442720563200 : Int) = (-194319343159816902199397656035379 : Int) * 205947915177795425527554176450560 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.hi)))) = N3.frac (-194319343159816902199397656035379) (257434893972244281909442720563200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (3068863081601193927639040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-2691334120031100000 : Int) * (157148464642155793327314923 : Int) * (3068863081601193927639040000000000000000 : Int) = (-4229390248019347941878420254275522541053 : Int) * 4682713442384634289 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G030082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-4229390248019347941878420254275522541053) (3068863081601193927639040000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (24550904652809551421112320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-2691334120031100000 : Int) * (1257187716482548928405104471 : Int) * (24550904652809551421112320000000000000000 : Int) = (-33835121966534688535687021166402492690481 : Int) * 4682713442384634289 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G030082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-33835121966534688535687021166402492690481) (24550904652809551421112320000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-592935421239899920218540670739477 : Int) * 1029739575888977127637770882252800 - (420784009266002850366163757856629 : Int) * 1029739575888977127637770882252800) * (514869787944488563818885441126400 : Int) = (-506859715252951385292352214298053 : Int) * 1029739575888977127637770882252800 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo))) = N3.frac (-506859715252951385292352214298053) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (205947915177795425527554176450560 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (1029739575888977127637770882252800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-118587084247489194127584457647023 : Int) * 1029739575888977127637770882252800 - (420784009263548900785545375352267 : Int) * 205947915177795425527554176450560) * (514869787944488563818885441126400 : Int) = (-506859715250497435711733831793691 : Int) * 205947915177795425527554176450560 * 1029739575888977127637770882252800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi))) = N3.frac (-506859715250497435711733831793691) (514869787944488563818885441126400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (3068863081601193927639040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (3142515795559622581902376960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-4229390248019347941878420254275522541053 : Int) * 514869787944488563818885441126400 + (-506859715252951385292352214298053 : Int) * 3068863081601193927639040000000000000000) * (3142515795559622581902376960000000000000000 : Int) = (-7424521805701251899980769273349649974616397 : Int) * 3068863081601193927639040000000000000000 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)))) = N3.frac (-7424521805701251899980769273349649974616397) (3142515795559622581902376960000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (24550904652809551421112320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (514869787944488563818885441126400 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (3142515795559622581902376960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-33835121966534688535687021166402492690481 : Int) * 514869787944488563818885441126400 + (-506859715250497435711733831793691 : Int) * 24550904652809551421112320000000000000000) * (3142515795559622581902376960000000000000000 : Int) = (-7424521803430902020456939147493433859303443 : Int) * 24550904652809551421112320000000000000000 * 514869787944488563818885441126400 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)))) = N3.frac (-7424521803430902020456939147493433859303443) (3142515795559622581902376960000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (3142515795559622581902376960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (3142515795559622581902376960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-7424521805701251899980769273349649974616397 : Int) * 1 + (0 : Int) * 3142515795559622581902376960000000000000000) * (3142515795559622581902376960000000000000000 : Int) = (-7424521805701251899980769273349649974616397 : Int) * 3142515795559622581902376960000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)))) + (0 : Rat)) = N3.frac (-7424521805701251899980769273349649974616397) (3142515795559622581902376960000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (3142515795559622581902376960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (3142515795559622581902376960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-7424521803430902020456939147493433859303443 : Int) * 1 + (0 : Int) * 3142515795559622581902376960000000000000000) * (3142515795559622581902376960000000000000000 : Int) = (-7424521803430902020456939147493433859303443 : Int) * 3142515795559622581902376960000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)))) + (0 : Rat)) = N3.frac (-7424521803430902020456939147493433859303443) (3142515795559622581902376960000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (3142515795559622581902376960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (3142515795559622581902376960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-194319343387064534155613666039741 : Int) * 3142515795559622581902376960000000000000000 - (-7424521803430902020456939147493433859303443 : Int) * 257434893972244281909442720563200) * (3142515795559622581902376960000000000000000 : Int) = (5052459506225524406252670763219251730397193 : Int) * 257434893972244281909442720563200 * 3142515795559622581902376960000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.lo)))) - (((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)))) + (0 : Rat))) = N3.frac (5052459506225524406252670763219251730397193) (3142515795559622581902376960000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (257434893972244281909442720563200 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (3142515795559622581902376960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (3142515795559622581902376960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-194319343159816902199397656035379 : Int) * 3142515795559622581902376960000000000000000 - (-7424521805701251899980769273349649974616397 : Int) * 257434893972244281909442720563200) * (3142515795559622581902376960000000000000000 : Int) = (5052459511269893230554528354949027416022647 : Int) * 257434893972244281909442720563200 * 3142515795559622581902376960000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.hi)))) - (((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)))) + (0 : Rat))) = N3.frac (5052459511269893230554528354949027416022647) (3142515795559622581902376960000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (8044840436632633809670085017600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (4022420218316316904835042508800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-52071543870737629842702100350478621113741 : Int) * (4022420218316316904835042508800000000000000 : Int) = (-52071543870737629842702100350478621113741 : Int) * 1 * 8044840436632633809670085017600000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo)))))) = N3.frac (-52071543870737629842702100350478621113741) (4022420218316316904835042508800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (386152340958366422864164080844800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (193076170479183211432082040422400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-2499433858623400131908237594443815615854791 : Int) * (193076170479183211432082040422400000000000000 : Int) = (-2499433858623400131908237594443815615854791 : Int) * 1 * 386152340958366422864164080844800000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi)))))) = N3.frac (-2499433858623400131908237594443815615854791) (193076170479183211432082040422400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (3142515795559622581902376960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (193076170479183211432082040422400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (4826904261979580285802051010560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((5052459506225524406252670763219251730397193 : Int) * 193076170479183211432082040422400000000000000 - (-2499433858623400131908237594443815615854791 : Int) * 3142515795559622581902376960000000000000000) * (4826904261979580285802051010560000000000000000 : Int) = (7823063648027990491301808232165866048286458223 : Int) * 3142515795559622581902376960000000000000000 * 193076170479183211432082040422400000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.lo)))) - (((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))))))) = N3.frac (7823063648027990491301808232165866048286458223) (4826904261979580285802051010560000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (3142515795559622581902376960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (4022420218316316904835042508800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (100560505457907922620876062720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((5052459511269893230554528354949027416022647 : Int) * 4022420218316316904835042508800000000000000 - (-52071543870737629842702100350478621113741 : Int) * 3142515795559622581902376960000000000000000) * (100560505457907922620876062720000000000000000 : Int) = (162980492957405024123812459867130842840568229 : Int) * 3142515795559622581902376960000000000000000 * 4022420218316316904835042508800000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.hi)))) - (((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))))))) = N3.frac (162980492957405024123812459867130842840568229) (100560505457907922620876062720000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (4826904261979580285802051010560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (25743489397224428190944272056320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (9653808523959160571604102021120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((7823063648027990491301808232165866048286458223 : Int) * 25743489397224428190944272056320000000000000 - (-21339742411936576279143256962584045178944933 : Int) * 4826904261979580285802051010560000000000000000) * (9653808523959160571604102021120000000000000000 : Int) = (23648530700532197087282337825300749038677266321 : Int) * 4826904261979580285802051010560000000000000000 * 25743489397224428190944272056320000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.lo)))) - (((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi)))))) = N3.frac (23648530700532197087282337825300749038677266321) (9653808523959160571604102021120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (100560505457907922620876062720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (25743489397224428190944272056320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (3217936174653053523868034007040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((162980492957405024123812459867130842840568229 : Int) * 25743489397224428190944272056320000000000000 - (-21339742412067764534685024888078865816444933 : Int) * 100560505457907922620876062720000000000000000) * (3217936174653053523868034007040000000000000000 : Int) = (7882843576145431338797626826758045197953799953 : Int) * 100560505457907922620876062720000000000000000 * 25743489397224428190944272056320000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.hi)))) - (((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo)))))) = N3.frac (7882843576145431338797626826758045197953799953) (3217936174653053523868034007040000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (35984056229 : Int) * (274877906944 : Int) = (35984056229 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G030082FS48.d.lo) = N3.frac (35984056229) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (71968113315 : Int) * (549755813888 : Int) = (71968113315 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G030082FS48.d.hi) = N3.frac (71968113315) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (9653808523959160571604102021120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (9653808523959160571604102021120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((23648530700532197087282337825300749038677266321 : Int) * 549755813888 - (71968113315 : Int) * 9653808523959160571604102021120000000000000000) * (9653808523959160571604102021120000000000000000 : Int) = (22384758006870155521061388607669499038677266321 : Int) * 9653808523959160571604102021120000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.lo)))) - (((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G030082FS48.d.hi)) = N3.frac (22384758006870155521061388607669499038677266321) (9653808523959160571604102021120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (3217936174653053523868034007040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (3217936174653053523868034007040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((7882843576145431338797626826758045197953799953 : Int) * 274877906944 - (35984056229 : Int) * 3217936174653053523868034007040000000000000000) * (3217936174653053523868034007040000000000000000 : Int) = (7461586016607774258545183236305545197953799953 : Int) * 3217936174653053523868034007040000000000000000 * 274877906944 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.hi)))) - (((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G030082FS48.d.lo)) = N3.frac (7461586016607774258545183236305545197953799953) (3217936174653053523868034007040000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G030082D.lo = N3.frac (22384758006870155521061388607669499038677266321) (9653808523959160571604102021120000000000000000) := by simp only [q11EdgeS005G030082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G030082D.hi = N3.frac (7461586016607774258545183236305545197953799953) (3217936174653053523868034007040000000000000000) := by simp only [q11EdgeS005G030082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (9653808523959160571604102021120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (9653808523959160571604102021120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (22384758006870155521061388607669499038677266321 : Int) * 9653808523959160571604102021120000000000000000 = (22384758006870155521061388607669499038677266321 : Int) * 9653808523959160571604102021120000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.lo)))) - (((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G030082FS48.d.hi)) = q11EdgeS005G030082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (3217936174653053523868034007040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (3217936174653053523868034007040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (7461586016607774258545183236305545197953799953 : Int) * 3217936174653053523868034007040000000000000000 = (7461586016607774258545183236305545197953799953 : Int) * 3217936174653053523868034007040000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E2.l.hi) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E2.a.hi)))) - (((q11EdgeS005G030082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * q11EdgeS005G030082E0.l.lo) + (q11EdgeS005G030082Yp * q11EdgeS005G030082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 0 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 5 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 6 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 7 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082PE.getD 8 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 0 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 1 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 2 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 4 dflt).l.hi) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G030082Xp * (q11EdgeS005G030082FE.getD 3 dflt).l.lo) + (q11EdgeS005G030082Yp * (q11EdgeS005G030082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G030082FS48.d.lo)) = q11EdgeS005G030082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G030082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G030082C q11LiteralS005G030082S = q11EdgeS005G030082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G030082C q11LiteralS005G030082S q11EdgeS005G030082X q11EdgeS005G030082Y q11EdgeS005G030082PE q11EdgeS005G030082FE q11EdgeS005G030082E0 q11EdgeS005G030082E2 q11LiteralS005G030082FS48 q11EdgeS005G030082W
    q11EdgeS005G030082X_exact q11EdgeS005G030082Y_exact q11EdgeS005G030082PE_exact q11EdgeS005G030082FE_exact q11EdgeS005G030082E0_exact q11EdgeS005G030082E2_exact q11LiteralS005G030082FS48_exact q11EdgeS005G030082WCore_exact
theorem q11EdgeS005G030082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G030082C q11LiteralS005G030082S = (q11EdgeS005G030082W, q11EdgeS005G030082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G030082C q11LiteralS005G030082S q11EdgeS005G030082X q11EdgeS005G030082Y q11EdgeS005G030082Xp q11EdgeS005G030082Yp q11EdgeS005G030082PE q11EdgeS005G030082FE q11EdgeS005G030082E0 q11EdgeS005G030082E2 q11LiteralS005G030082FS48 q11EdgeS005G030082W q11EdgeS005G030082D
    q11EdgeS005G030082X_exact q11EdgeS005G030082Y_exact q11EdgeS005G030082Xp_exact q11EdgeS005G030082Yp_exact q11EdgeS005G030082PE_exact q11EdgeS005G030082FE_exact q11EdgeS005G030082E0_exact q11EdgeS005G030082E2_exact q11LiteralS005G030082FS48_exact q11EdgeS005G030082WCore_exact q11EdgeS005G030082DCore_exact
def q11EdgeS005G030082TAtanMagnitude : Rat := ((2105401017 : Rat) / 500000000)
def q11EdgeS005G030082TAtanReduced : Rat := ((500000000 : Rat) / 2105401017)
def q11EdgeS005G030082TAtanRatio : Rat := ((-105401017 : Rat) / 8921604068)
def q11EdgeS005G030082TAtanDown : Rat := ((-6494888301 : Rat) / 549755813888)
def q11EdgeS005G030082TAtanUp : Rat := ((-12989776601 : Rat) / 1099511627776)
def q11EdgeS005G030082TAtanIndex : Nat := 1
theorem q11EdgeS005G030082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G030082T = q11EdgeS005G030082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G030082T = N3.frac (2105401017) (500000000) := by simp only [q11LiteralS005G030082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 500000000 ≤ (2105401017 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G030082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G030082TAtanMagnitude = N3.frac (2105401017) (500000000) := by simp only [q11EdgeS005G030082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2105401017 : Int) * 500000000 = (2105401017 : Int) * 500000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G030082T = q11EdgeS005G030082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G030082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082TAtanMagnitude = q11EdgeS005G030082TAtanReduced := by
  have hBridge1 : q11EdgeS005G030082TAtanMagnitude = N3.frac (2105401017) (500000000) := by simp only [q11EdgeS005G030082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G030082TAtanReduced = N3.frac (500000000) (2105401017) := by simp only [q11EdgeS005G030082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (500000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 500000000 < (2105401017 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G030082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2105401017 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2105401017 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 500000000 * (2105401017 : Int) = (500000000 : Int) * 1 * (2105401017 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G030082TAtanMagnitude) = N3.frac (500000000) (2105401017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G030082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G030082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G030082TAtanMagnitude) = N3.frac (500000000) (2105401017) := hBridge14.trans hBridge13
  have hInt16 : (2105401017 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2105401017 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (500000000 : Int) * 2105401017 = (500000000 : Int) * 2105401017 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G030082TAtanMagnitude) = q11EdgeS005G030082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G030082TAtanIndex_exact : atIdx q11EdgeS005G030082TAtanReduced = q11EdgeS005G030082TAtanIndex := by
  have hBridge1 : q11EdgeS005G030082TAtanReduced = N3.frac (500000000) (2105401017) := by simp only [q11EdgeS005G030082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (2105401017 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 2105401017 ≤ (500000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (2105401017 : Int) := by decide +kernel
  have hInt31 : 0 < (8 : Int) := by decide +kernel
  have hInt32 : (500000000 : Int) * 8 < (3 : Int) * 2105401017 := by decide +kernel
  have hBridge33 : q11EdgeS005G030082TAtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge17] using N3.lt hInt30 hInt31 hInt32
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_pos hBridge33, q11EdgeS005G030082TAtanIndex]
theorem q11EdgeS005G030082TAtanRatio_exact : (q11EdgeS005G030082TAtanReduced - (q11EdgeS005G030082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082TAtanReduced * ((q11EdgeS005G030082TAtanIndex : Rat) / 4)) = q11EdgeS005G030082TAtanRatio := by
  have hBridge1 : q11EdgeS005G030082TAtanReduced = N3.frac (500000000) (2105401017) := by simp only [q11EdgeS005G030082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G030082TAtanRatio = N3.frac (-105401017) (8921604068) := by simp only [q11EdgeS005G030082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge5 : (q11EdgeS005G030082TAtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G030082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G030082TAtanIndex : Rat) = N3.frac (1) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G030082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (2105401017 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8421604068 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((500000000 : Int) * 4 - (1 : Int) * 2105401017) * (8421604068 : Int) = (-105401017 : Int) * 2105401017 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G030082TAtanReduced - ((q11EdgeS005G030082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-105401017) (8421604068) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (2105401017 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2105401017 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (500000000 : Int) * (1 : Int) * (2105401017 : Int) = (125000000 : Int) * 2105401017 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G030082TAtanReduced * ((q11EdgeS005G030082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (125000000) (2105401017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2105401017 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2105401017 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2105401017 + (125000000 : Int) * 1) * (2105401017 : Int) = (2230401017 : Int) * 1 * 2105401017 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G030082TAtanReduced * ((q11EdgeS005G030082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (2230401017) (2105401017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8421604068 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2105401017 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8921604068 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2230401017 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-105401017 : Int) * 2105401017 * (8921604068 : Int) = (-105401017 : Int) * 8421604068 * (2230401017 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G030082TAtanReduced - ((q11EdgeS005G030082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082TAtanReduced * ((q11EdgeS005G030082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-105401017) (8921604068) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (8921604068 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8921604068 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-105401017 : Int) * 8921604068 = (-105401017 : Int) * 8921604068 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082TAtanReduced - ((q11EdgeS005G030082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082TAtanReduced * ((q11EdgeS005G030082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082TAtanDown_exact : rdn q11EdgeS005G030082TAtanRatio = q11EdgeS005G030082TAtanDown := by
  have hBridge1 : q11EdgeS005G030082TAtanRatio = N3.frac (-105401017) (8921604068) := by simp only [q11EdgeS005G030082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (8921604068 : Nat) := by decide +kernel
  have hInt3 : (-12989776602 : Int) * 8921604068 ≤ (-105401017 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-105401017 : Int) * 1099511627776 < ((-12989776602 : Int)+1) * 8921604068 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G030082TAtanRatio * (1099511627776 : Rat)⌋ = (-12989776602 : Int) := N3.floor_mul (-12989776602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G030082TAtanRatio) = N3.frac (-12989776602) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-12989776602 : Int) * 549755813888 = (-6494888301 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G030082TAtanRatio) = q11EdgeS005G030082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G030082TAtanUp_exact : rup q11EdgeS005G030082TAtanRatio = q11EdgeS005G030082TAtanUp := by
  have hBridge1 : q11EdgeS005G030082TAtanRatio = N3.frac (-105401017) (8921604068) := by simp only [q11EdgeS005G030082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G030082TAtanRatio) = N3.frac (105401017) (8921604068) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-105401017) (8921604068))
  have hInt3 : 0 < (8921604068 : Nat) := by decide +kernel
  have hInt4 : (12989776601 : Int) * 8921604068 ≤ (105401017 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (105401017 : Int) * 1099511627776 < ((12989776601 : Int)+1) * 8921604068 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G030082TAtanRatio) * (1099511627776 : Rat)⌋ = (12989776601 : Int) := N3.floor_mul (12989776601 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G030082TAtanRatio) = N3.frac (-12989776601) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082TAtanUp = N3.frac (-12989776601) (1099511627776) := by simp only [q11EdgeS005G030082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-12989776601 : Int) * 1099511627776 = (-12989776601 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G030082TAtanRatio) = q11EdgeS005G030082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G030082TAtanH0 : Rat := ((88256387941403681292168396237433675958939600047807450031198478696450221719966813177163626728169983356247941293836920303 : Rat) / (35 * 2 ^ 390))
def q11EdgeS005G030082TAtanH1 : Rat := ((292005024217624376746597511830285402583832053188448547801199672570868140236727105114968331710011 : Rat) / (105 * 2 ^ 312))
def q11EdgeS005G030082TAtanH2 : Rat := ((193229633750577302475640949693812541845200035750690353124091260663369983 : Rat) / (35 * 2 ^ 234))
def q11EdgeS005G030082TAtanH3 : Rat := ((91333937418817728358468607118185275927313899461 : Rat) / (7 * 2 ^ 156))
def q11EdgeS005G030082TAtanH4 : Rat := ((302196941070349820949325 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G030082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082TAtanP1 : Rat := ((42183574042466666601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G030082TAtanP2 : Rat := ((1779453918996267547996641720200488893201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G030082TAtanP3 : Rat := ((75063726147136534144572242279733767461923769078770362679801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G030082TAtanP4 : Rat := ((3166456249831175108310303346897280226681303577140400086655677687736961984026401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G030082TAtanP5 : Rat := ((133572441666984704556598972056952807526808791042911399135536247708559201837204655297434658848933001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G030082TAtanP6 : Rat := ((5634562983092308988884790043459975051616825682041102479572622806367594966870592368375063716040006216645386178053399601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G030082TAtanH6_exact : hsum (-q11EdgeS005G030082TAtanDown ^ 2) 6 0 = q11EdgeS005G030082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G030082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G030082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G030082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G030082TAtanH5_exact : hsum (-q11EdgeS005G030082TAtanDown ^ 2) 5 1 = q11EdgeS005G030082TAtanH5 := by
  have hBridge1 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6494888301 : Int) * (-6494888301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082TAtanDown ^ 2) = (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) := pow_two q11EdgeS005G030082TAtanDown
  have hBridge8 : (q11EdgeS005G030082TAtanDown ^ 2) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082TAtanDown ^ 2)) = N3.frac (-42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-42183574042466666601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH6)) = q11EdgeS005G030082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G030082TAtanDown ^ 2) 5 0 q11EdgeS005G030082TAtanH6 q11EdgeS005G030082TAtanH5
    q11EdgeS005G030082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_0f7395684671477a : q11EdgeS005G030082TAtanH4 = N3.frac (302196941070349820949325) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082TAtanH4_exact : hsum (-q11EdgeS005G030082TAtanDown ^ 2) 4 2 = q11EdgeS005G030082TAtanH4 := by
  have hBridge1 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6494888301 : Int) * (-6494888301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082TAtanDown ^ 2) = (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) := pow_two q11EdgeS005G030082TAtanDown
  have hBridge8 : (q11EdgeS005G030082TAtanDown ^ 2) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082TAtanDown ^ 2)) = N3.frac (-42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (-42183574042466666601 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-3834870367496969691 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH5) = N3.frac (-3834870367496969691) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt20 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-3834870367496969691 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302196941070349820949325 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH5)) = N3.frac (302196941070349820949325) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082TAtanH4 = N3.frac (302196941070349820949325) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0f7395684671477a
  have hInt23 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt24 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt25 : (302196941070349820949325 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302196941070349820949325 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH5)) = q11EdgeS005G030082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G030082TAtanDown ^ 2) 4 1 q11EdgeS005G030082TAtanH5 q11EdgeS005G030082TAtanH4
    q11EdgeS005G030082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_06b879a932ddadfc : q11EdgeS005G030082TAtanH3 = N3.frac (91333937418817728358468607118185275927313899461) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082TAtanH3_exact : hsum (-q11EdgeS005G030082TAtanDown ^ 2) 3 3 = q11EdgeS005G030082TAtanH3 := by
  have hBridge1 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6494888301 : Int) * (-6494888301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082TAtanDown ^ 2) = (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) := pow_two q11EdgeS005G030082TAtanDown
  have hBridge8 : (q11EdgeS005G030082TAtanDown ^ 2) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082TAtanDown ^ 2)) = N3.frac (-42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082TAtanH4 = N3.frac (302196941070349820949325) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0f7395684671477a
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (-42183574042466666601 : Int) * (302196941070349820949325 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-1416416337672004180242132368916114454554925 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH4) = N3.frac (-1416416337672004180242132368916114454554925) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt20 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-1416416337672004180242132368916114454554925 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91333937418817728358468607118185275927313899461 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH4)) = N3.frac (91333937418817728358468607118185275927313899461) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082TAtanH3 = N3.frac (91333937418817728358468607118185275927313899461) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_06b879a932ddadfc
  have hInt23 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt24 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt25 : (91333937418817728358468607118185275927313899461 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91333937418817728358468607118185275927313899461 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH4)) = q11EdgeS005G030082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G030082TAtanDown ^ 2) 3 2 q11EdgeS005G030082TAtanH4 q11EdgeS005G030082TAtanH3
    q11EdgeS005G030082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_e030923c70c5efa5 : q11EdgeS005G030082TAtanH2 = N3.frac (193229633750577302475640949693812541845200035750690353124091260663369983) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082TAtanH2_exact : hsum (-q11EdgeS005G030082TAtanDown ^ 2) 2 4 = q11EdgeS005G030082TAtanH2 := by
  have hBridge1 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6494888301 : Int) * (-6494888301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082TAtanDown ^ 2) = (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) := pow_two q11EdgeS005G030082TAtanDown
  have hBridge8 : (q11EdgeS005G030082TAtanDown ^ 2) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082TAtanDown ^ 2)) = N3.frac (-42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082TAtanH3 = N3.frac (91333937418817728358468607118185275927313899461) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_06b879a932ddadfc
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt13 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (-42183574042466666601 : Int) * (91333937418817728358468607118185275927313899461 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-3852791911696714506442889988834164686203094016094084091883520602061 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH3) = N3.frac (-3852791911696714506442889988834164686203094016094084091883520602061) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt19 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt20 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-3852791911696714506442889988834164686203094016094084091883520602061 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (193229633750577302475640949693812541845200035750690353124091260663369983 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH3)) = N3.frac (193229633750577302475640949693812541845200035750690353124091260663369983) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082TAtanH2 = N3.frac (193229633750577302475640949693812541845200035750690353124091260663369983) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e030923c70c5efa5
  have hInt23 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt24 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt25 : (193229633750577302475640949693812541845200035750690353124091260663369983 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (193229633750577302475640949693812541845200035750690353124091260663369983 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH3)) = q11EdgeS005G030082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G030082TAtanDown ^ 2) 2 3 q11EdgeS005G030082TAtanH3 q11EdgeS005G030082TAtanH2
    q11EdgeS005G030082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_83e37e6d01a3a3b5 : q11EdgeS005G030082TAtanH1 = N3.frac (292005024217624376746597511830285402583832053188448547801199672570868140236727105114968331710011) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082TAtanH1_exact : hsum (-q11EdgeS005G030082TAtanDown ^ 2) 1 5 = q11EdgeS005G030082TAtanH1 := by
  have hBridge1 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6494888301 : Int) * (-6494888301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082TAtanDown ^ 2) = (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) := pow_two q11EdgeS005G030082TAtanDown
  have hBridge8 : (q11EdgeS005G030082TAtanDown ^ 2) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082TAtanDown ^ 2)) = N3.frac (-42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082TAtanH2 = N3.frac (193229633750577302475640949693812541845200035750690353124091260663369983) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e030923c70c5efa5
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt13 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (-42183574042466666601 : Int) * (193229633750577302475640949693812541845200035750690353124091260663369983 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-8151116562516193615620686694350194835485242500024363332474082858654299114948361161172037783 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH2) = N3.frac (-8151116562516193615620686694350194835485242500024363332474082858654299114948361161172037783) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt19 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt20 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-8151116562516193615620686694350194835485242500024363332474082858654299114948361161172037783 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (292005024217624376746597511830285402583832053188448547801199672570868140236727105114968331710011 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH2)) = N3.frac (292005024217624376746597511830285402583832053188448547801199672570868140236727105114968331710011) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082TAtanH1 = N3.frac (292005024217624376746597511830285402583832053188448547801199672570868140236727105114968331710011) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_83e37e6d01a3a3b5
  have hInt23 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt24 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt25 : (292005024217624376746597511830285402583832053188448547801199672570868140236727105114968331710011 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (292005024217624376746597511830285402583832053188448547801199672570868140236727105114968331710011 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH2)) = q11EdgeS005G030082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G030082TAtanDown ^ 2) 1 4 q11EdgeS005G030082TAtanH2 q11EdgeS005G030082TAtanH1
    q11EdgeS005G030082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_377f125dfa28577f : q11EdgeS005G030082TAtanH0 = N3.frac (88256387941403681292168396237433675958939600047807450031198478696450221719966813177163626728169983356247941293836920303) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082TAtanH0_exact : hsum (-q11EdgeS005G030082TAtanDown ^ 2) 0 6 = q11EdgeS005G030082TAtanH0 := by
  have hBridge1 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6494888301 : Int) * (-6494888301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082TAtanDown ^ 2) = (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) := pow_two q11EdgeS005G030082TAtanDown
  have hBridge8 : (q11EdgeS005G030082TAtanDown ^ 2) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082TAtanDown ^ 2)) = N3.frac (-42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082TAtanH1 = N3.frac (292005024217624376746597511830285402583832053188448547801199672570868140236727105114968331710011) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_83e37e6d01a3a3b5
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (-42183574042466666601 : Int) * (292005024217624376746597511830285402583832053188448547801199672570868140236727105114968331710011 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-4105938519952143336653586888018964439015918035150505005698529060195048186938592404329682772227679158905404450347537 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH1) = N3.frac (-4105938519952143336653586888018964439015918035150505005698529060195048186938592404329682772227679158905404450347537) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt19 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt20 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-4105938519952143336653586888018964439015918035150505005698529060195048186938592404329682772227679158905404450347537 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88256387941403681292168396237433675958939600047807450031198478696450221719966813177163626728169983356247941293836920303 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH1)) = N3.frac (88256387941403681292168396237433675958939600047807450031198478696450221719966813177163626728169983356247941293836920303) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082TAtanH0 = N3.frac (88256387941403681292168396237433675958939600047807450031198478696450221719966813177163626728169983356247941293836920303) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_377f125dfa28577f
  have hInt23 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt24 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt25 : (88256387941403681292168396237433675958939600047807450031198478696450221719966813177163626728169983356247941293836920303 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88256387941403681292168396237433675958939600047807450031198478696450221719966813177163626728169983356247941293836920303 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G030082TAtanDown ^ 2)) * q11EdgeS005G030082TAtanH1)) = q11EdgeS005G030082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G030082TAtanDown ^ 2) 0 5 q11EdgeS005G030082TAtanH1 q11EdgeS005G030082TAtanH0
    q11EdgeS005G030082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G030082TAtanP0_exact : (q11EdgeS005G030082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G030082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_a4685a854799b8e6 : q11EdgeS005G030082TAtanP1 = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082TAtanP1_exact : (q11EdgeS005G030082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082TAtanP1 := by
  have hBridge1 : q11EdgeS005G030082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-6494888301 : Int) * (-6494888301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G030082TAtanDown ^ 2) = (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) := pow_two q11EdgeS005G030082TAtanDown
  have hBridge9 : (q11EdgeS005G030082TAtanDown ^ 2) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (42183574042466666601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G030082TAtanP0 * (q11EdgeS005G030082TAtanDown ^ 2)) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G030082TAtanP1 = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4685a854799b8e6
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42183574042466666601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (42183574042466666601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082TAtanP0 * (q11EdgeS005G030082TAtanDown ^ 2)) = q11EdgeS005G030082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082TAtanDown ^ 2) 0 q11EdgeS005G030082TAtanP0 q11EdgeS005G030082TAtanP1 q11EdgeS005G030082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_58d9e8aafed2a75e : q11EdgeS005G030082TAtanP2 = N3.frac (1779453918996267547996641720200488893201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082TAtanP2_exact : (q11EdgeS005G030082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082TAtanP2 := by
  have hBridge1 : q11EdgeS005G030082TAtanP1 = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4685a854799b8e6
  have hBridge2 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-6494888301 : Int) * (-6494888301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G030082TAtanDown ^ 2) = (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) := pow_two q11EdgeS005G030082TAtanDown
  have hBridge9 : (q11EdgeS005G030082TAtanDown ^ 2) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (42183574042466666601 : Int) * (42183574042466666601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1779453918996267547996641720200488893201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G030082TAtanP1 * (q11EdgeS005G030082TAtanDown ^ 2)) = N3.frac (1779453918996267547996641720200488893201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G030082TAtanP2 = N3.frac (1779453918996267547996641720200488893201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58d9e8aafed2a75e
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1779453918996267547996641720200488893201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1779453918996267547996641720200488893201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082TAtanP1 * (q11EdgeS005G030082TAtanDown ^ 2)) = q11EdgeS005G030082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082TAtanDown ^ 2) 1 q11EdgeS005G030082TAtanP1 q11EdgeS005G030082TAtanP2 q11EdgeS005G030082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_ff95ae5aa7b74207 : q11EdgeS005G030082TAtanP3 = N3.frac (75063726147136534144572242279733767461923769078770362679801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082TAtanP3_exact : (q11EdgeS005G030082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082TAtanP3 := by
  have hBridge1 : q11EdgeS005G030082TAtanP2 = N3.frac (1779453918996267547996641720200488893201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58d9e8aafed2a75e
  have hBridge2 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-6494888301 : Int) * (-6494888301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G030082TAtanDown ^ 2) = (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) := pow_two q11EdgeS005G030082TAtanDown
  have hBridge9 : (q11EdgeS005G030082TAtanDown ^ 2) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1779453918996267547996641720200488893201 : Int) * (42183574042466666601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (75063726147136534144572242279733767461923769078770362679801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G030082TAtanP2 * (q11EdgeS005G030082TAtanDown ^ 2)) = N3.frac (75063726147136534144572242279733767461923769078770362679801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G030082TAtanP3 = N3.frac (75063726147136534144572242279733767461923769078770362679801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ff95ae5aa7b74207
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75063726147136534144572242279733767461923769078770362679801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (75063726147136534144572242279733767461923769078770362679801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082TAtanP2 * (q11EdgeS005G030082TAtanDown ^ 2)) = q11EdgeS005G030082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082TAtanDown ^ 2) 2 q11EdgeS005G030082TAtanP2 q11EdgeS005G030082TAtanP3 q11EdgeS005G030082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_1a08535b38859dbf : q11EdgeS005G030082TAtanP4 = N3.frac (3166456249831175108310303346897280226681303577140400086655677687736961984026401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082TAtanP4_exact : (q11EdgeS005G030082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082TAtanP4 := by
  have hBridge1 : q11EdgeS005G030082TAtanP3 = N3.frac (75063726147136534144572242279733767461923769078770362679801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ff95ae5aa7b74207
  have hBridge2 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-6494888301 : Int) * (-6494888301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G030082TAtanDown ^ 2) = (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) := pow_two q11EdgeS005G030082TAtanDown
  have hBridge9 : (q11EdgeS005G030082TAtanDown ^ 2) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (75063726147136534144572242279733767461923769078770362679801 : Int) * (42183574042466666601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3166456249831175108310303346897280226681303577140400086655677687736961984026401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G030082TAtanP3 * (q11EdgeS005G030082TAtanDown ^ 2)) = N3.frac (3166456249831175108310303346897280226681303577140400086655677687736961984026401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G030082TAtanP4 = N3.frac (3166456249831175108310303346897280226681303577140400086655677687736961984026401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a08535b38859dbf
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3166456249831175108310303346897280226681303577140400086655677687736961984026401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3166456249831175108310303346897280226681303577140400086655677687736961984026401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082TAtanP3 * (q11EdgeS005G030082TAtanDown ^ 2)) = q11EdgeS005G030082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082TAtanDown ^ 2) 3 q11EdgeS005G030082TAtanP3 q11EdgeS005G030082TAtanP4 q11EdgeS005G030082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_defe3062979a214a : q11EdgeS005G030082TAtanP5 = N3.frac (133572441666984704556598972056952807526808791042911399135536247708559201837204655297434658848933001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082TAtanP5_exact : (q11EdgeS005G030082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082TAtanP5 := by
  have hBridge1 : q11EdgeS005G030082TAtanP4 = N3.frac (3166456249831175108310303346897280226681303577140400086655677687736961984026401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1a08535b38859dbf
  have hBridge2 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-6494888301 : Int) * (-6494888301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G030082TAtanDown ^ 2) = (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) := pow_two q11EdgeS005G030082TAtanDown
  have hBridge9 : (q11EdgeS005G030082TAtanDown ^ 2) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (3166456249831175108310303346897280226681303577140400086655677687736961984026401 : Int) * (42183574042466666601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (133572441666984704556598972056952807526808791042911399135536247708559201837204655297434658848933001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G030082TAtanP4 * (q11EdgeS005G030082TAtanDown ^ 2)) = N3.frac (133572441666984704556598972056952807526808791042911399135536247708559201837204655297434658848933001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G030082TAtanP5 = N3.frac (133572441666984704556598972056952807526808791042911399135536247708559201837204655297434658848933001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_defe3062979a214a
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133572441666984704556598972056952807526808791042911399135536247708559201837204655297434658848933001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (133572441666984704556598972056952807526808791042911399135536247708559201837204655297434658848933001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082TAtanP4 * (q11EdgeS005G030082TAtanDown ^ 2)) = q11EdgeS005G030082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082TAtanDown ^ 2) 4 q11EdgeS005G030082TAtanP4 q11EdgeS005G030082TAtanP5 q11EdgeS005G030082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_c9fad0ec13e60faa : q11EdgeS005G030082TAtanP6 = N3.frac (5634562983092308988884790043459975051616825682041102479572622806367594966870592368375063716040006216645386178053399601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082TAtanP6_exact : (q11EdgeS005G030082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082TAtanP6 := by
  have hBridge1 : q11EdgeS005G030082TAtanP5 = N3.frac (133572441666984704556598972056952807526808791042911399135536247708559201837204655297434658848933001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_defe3062979a214a
  have hBridge2 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-6494888301 : Int) * (-6494888301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (42183574042466666601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G030082TAtanDown ^ 2) = (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanDown) := pow_two q11EdgeS005G030082TAtanDown
  have hBridge9 : (q11EdgeS005G030082TAtanDown ^ 2) = N3.frac (42183574042466666601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (133572441666984704556598972056952807526808791042911399135536247708559201837204655297434658848933001 : Int) * (42183574042466666601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5634562983092308988884790043459975051616825682041102479572622806367594966870592368375063716040006216645386178053399601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G030082TAtanP5 * (q11EdgeS005G030082TAtanDown ^ 2)) = N3.frac (5634562983092308988884790043459975051616825682041102479572622806367594966870592368375063716040006216645386178053399601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G030082TAtanP6 = N3.frac (5634562983092308988884790043459975051616825682041102479572622806367594966870592368375063716040006216645386178053399601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c9fad0ec13e60faa
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5634562983092308988884790043459975051616825682041102479572622806367594966870592368375063716040006216645386178053399601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5634562983092308988884790043459975051616825682041102479572622806367594966870592368375063716040006216645386178053399601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082TAtanP5 * (q11EdgeS005G030082TAtanDown ^ 2)) = q11EdgeS005G030082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082TAtanDown ^ 2) 5 q11EdgeS005G030082TAtanP5 q11EdgeS005G030082TAtanP6 q11EdgeS005G030082TAtanP5_exact hBridge19
def q11EdgeS005G030082TAtanSeries : QI := ⟨((-2252168343525191772477729121935583449122290725302580834091909462542444080242753549862267332918759531969572519961129196129298635554616377973801379424676151 : Rat) / (455 * 2 ^ 507)), ((-2252168343351803638884736269053872074080955191160471652049787909592053907321244199535602472987796489182604678146641452759531656274435905250348132568880841 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS005G030082TAtanShifted : QI := ⟨((4239189133883973307322678676088234424456106545368239299771432874571513673742433021855345827713623695505207834725292097297924326391582042457709261071709519900046634885753 : Rat) / (43392181396484375 * 2 ^ 507)), ((4239189133900508888336766104266015909065755428236871419073449706777618558805654298032037123770006784088178562852639000106562160964122198802562364032130132290836783324551 : Rat) / (43392181396484375 * 2 ^ 507))⟩
def q11EdgeS005G030082TAtanPositive : QI := ⟨((24319558718723012618199505582160503258352362289383579375354943510888072968509368060081083767392456904909558606198533237911101309013648791627992910365428145979519267086969 : Rat) / (43392181396484375 * 2 ^ 507)), ((24319558718739548199304498328123486436739843283583788497480359521008581813485607986922065888483271568350432648047089026919913303820444308831561458377629633238428585450887 : Rat) / (43392181396484375 * 2 ^ 507))⟩
def q11EdgeS005G030082TAtanValue : QI := ⟨((1470741109821 : Rat) / 1099511627776), ((1470741109823 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bfd03c5f8438d300 : q11EdgeS005G030082TAtanSeries.lo = N3.frac (-2252168343525191772477729121935583449122290725302580834091909462542444080242753549862267332918759531969572519961129196129298635554616377973801379424676151) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_38876dacbe3d7277 : q11EdgeS005G030082TAtanSeries.hi = N3.frac (-2252168343351803638884736269053872074080955191160471652049787909592053907321244199535602472987796489182604678146641452759531656274435905250348132568880841) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G030082TAtanSeries_exact : atser q11EdgeS005G030082TAtanRatio = q11EdgeS005G030082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G030082TAtanRatio q11EdgeS005G030082TAtanDown q11EdgeS005G030082TAtanUp q11EdgeS005G030082TAtanH0 q11EdgeS005G030082TAtanP6 q11EdgeS005G030082TAtanSeries
    q11EdgeS005G030082TAtanDown_exact q11EdgeS005G030082TAtanUp_exact q11EdgeS005G030082TAtanH0_exact q11EdgeS005G030082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G030082TAtanSeries.lo = N3.frac (-2252168343525191772477729121935583449122290725302580834091909462542444080242753549862267332918759531969572519961129196129298635554616377973801379424676151) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfd03c5f8438d300
      have hBridge3 : q11EdgeS005G030082TAtanSeries.hi = N3.frac (-2252168343351803638884736269053872074080955191160471652049787909592053907321244199535602472987796489182604678146641452759531656274435905250348132568880841) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38876dacbe3d7277
      have hBridge4 : q11EdgeS005G030082TAtanDown = N3.frac (-6494888301) (549755813888) := by simp only [q11EdgeS005G030082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G030082TAtanUp = N3.frac (-12989776601) (1099511627776) := by simp only [q11EdgeS005G030082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G030082TAtanH0 = N3.frac (88256387941403681292168396237433675958939600047807450031198478696450221719966813177163626728169983356247941293836920303) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_377f125dfa28577f
      have hBridge7 : q11EdgeS005G030082TAtanP6 = N3.frac (5634562983092308988884790043459975051616825682041102479572622806367594966870592368375063716040006216645386178053399601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c9fad0ec13e60faa
      have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-6494888301 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
      have hBridge11 : q11EdgeS005G030082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G030082TAtanDown) = N3.frac (6494888301) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6494888301) (549755813888))
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
      have hInt15 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
      have hInt16 : (-6494888301 : Int) * (88256387941403681292168396237433675958939600047807450031198478696450221719966813177163626728169983356247941293836920303 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (-573215381529140243142837079644440400249141764716123647908273084294572275277868553012612679599522132039859469164676217077824075203 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanH0) = N3.frac (-573215381529140243142837079644440400249141764716123647908273084294572275277868553012612679599522132039859469164676217077824075203) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (6494888301 : Int) * (5634562983092308988884790043459975051616825682041102479572622806367594966870592368375063716040006216645386178053399601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (36595857200133898454984961890109473524497992257045102295718319344962680855834292954299083709437822424457390153466128021812967901 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G030082TAtanDown) * q11EdgeS005G030082TAtanP6) = N3.frac (36595857200133898454984961890109473524497992257045102295718319344962680855834292954299083709437822424457390153466128021812967901) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (36595857200133898454984961890109473524497992257045102295718319344962680855834292954299083709437822424457390153466128021812967901 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (36595857200133898454984961890109473524497992257045102295718319344962680855834292954299083709437822424457390153466128021812967901 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G030082TAtanDown) * q11EdgeS005G030082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (36595857200133898454984961890109473524497992257045102295718319344962680855834292954299083709437822424457390153466128021812967901) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
      have hInt34 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
      have hInt36 : ((-573215381529140243142837079644440400249141764716123647908273084294572275277868553012612679599522132039859469164676217077824075203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (36595857200133898454984961890109473524497992257045102295718319344962680855834292954299083709437822424457390153466128021812967901 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (-2252168343525191772477729121935583449122290725302580834091909462542444080242753549862267332918759531969572519961129196129298635554616377973801379424676151 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanH0) - (((-q11EdgeS005G030082TAtanDown) * q11EdgeS005G030082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-2252168343525191772477729121935583449122290725302580834091909462542444080242753549862267332918759531969572519961129196129298635554616377973801379424676151) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
      have hInt39 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
      have hInt41 : ((-573215381529140243142837079644440400249141764716123647908273084294572275277868553012612679599522132039859469164676217077824075203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (36595857200133898454984961890109473524497992257045102295718319344962680855834292954299083709437822424457390153466128021812967901 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (-2252168343525191772477726560225579439749398876355248526428762747682986087085592849579913185531099623569065719025269535481728923537305635344839852516923081 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanH0) + (((-q11EdgeS005G030082TAtanDown) * q11EdgeS005G030082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-2252168343525191772477726560225579439749398876355248526428762747682986087085592849579913185531099623569065719025269535481728923537305635344839852516923081) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-12989776601 : Int) * 549755813888 - (-6494888301 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have hBridge47 : (q11EdgeS005G030082TAtanUp - q11EdgeS005G030082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
      have hInt51 : ((-2252168343525191772477726560225579439749398876355248526428762747682986087085592849579913185531099623569065719025269535481728923537305635344839852516923081 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (-2252168343351803638884736269053872074080955191160471652049787909592053907321244199535602472987796489182604678146641452759531656274435905250348132568880841 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanH0) + (((-q11EdgeS005G030082TAtanDown) * q11EdgeS005G030082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G030082TAtanUp - q11EdgeS005G030082TAtanDown)) = N3.frac (-2252168343351803638884736269053872074080955191160471652049787909592053907321244199535602472987796489182604678146641452759531656274435905250348132568880841) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
      have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
      have hInt55 : (-2252168343525191772477729121935583449122290725302580834091909462542444080242753549862267332918759531969572519961129196129298635554616377973801379424676151 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (-2252168343525191772477729121935583449122290725302580834091909462542444080242753549862267332918759531969572519961129196129298635554616377973801379424676151 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanH0) - (((-q11EdgeS005G030082TAtanDown) * q11EdgeS005G030082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G030082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
      have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
      have hInt59 : (-2252168343351803638884736269053872074080955191160471652049787909592053907321244199535602472987796489182604678146641452759531656274435905250348132568880841 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (-2252168343351803638884736269053872074080955191160471652049787909592053907321244199535602472987796489182604678146641452759531656274435905250348132568880841 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G030082TAtanDown * q11EdgeS005G030082TAtanH0) + (((-q11EdgeS005G030082TAtanDown) * q11EdgeS005G030082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G030082TAtanUp - q11EdgeS005G030082TAtanDown)) = q11EdgeS005G030082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_6542c5798f3f91fe : q11EdgeS005G030082TAtanShifted.lo = N3.frac (4239189133883973307322678676088234424456106545368239299771432874571513673742433021855345827713623695505207834725292097297924326391582042457709261071709519900046634885753) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_d35e72dacd1271f9 : q11EdgeS005G030082TAtanShifted.hi = N3.frac (4239189133900508888336766104266015909065755428236871419073449706777618558805654298032037123770006784088178562852639000106562160964122198802562364032130132290836783324551) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G030082TAtanShifted_exact : atanS q11EdgeS005G030082TAtanReduced = q11EdgeS005G030082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G030082TAtanReduced q11EdgeS005G030082TAtanRatio q11EdgeS005G030082TAtanIndex q11EdgeS005G030082TAtanSeries q11EdgeS005G030082TAtanShifted
    q11EdgeS005G030082TAtanIndex_exact q11EdgeS005G030082TAtanRatio_exact q11EdgeS005G030082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G030082TAtanShifted.lo = N3.frac (4239189133883973307322678676088234424456106545368239299771432874571513673742433021855345827713623695505207834725292097297924326391582042457709261071709519900046634885753) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6542c5798f3f91fe
      have hBridge3 : q11EdgeS005G030082TAtanShifted.hi = N3.frac (4239189133900508888336766104266015909065755428236871419073449706777618558805654298032037123770006784088178562852639000106562160964122198802562364032130132290836783324551) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d35e72dacd1271f9
      have hInt4 : (10 : Int)^21 = 1000000000000000000000 := by decide +kernel
      have hBridge5 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
      have hBridge6 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt4
      have hBridge7 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge6.trans hBridge5
      have hBridge8 : (244978663126864154172 : Rat) = N3.frac (244978663126864154172) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (244978663126864154172 : Int)
      have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt11 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (244978663126864154172 : Int) * 1 * (250000000000000000000 : Int) = (61244665781716038543 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge14 : ((244978663126864154172 : Rat) / ((10 : Rat)^21)) = N3.frac (61244665781716038543) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge8 hBridge7).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
      have hBridge15 : (244978663126864154174 : Rat) = N3.frac (244978663126864154174) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (244978663126864154174 : Int)
      have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt19 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt20 : (244978663126864154174 : Int) * 1 * (500000000000000000000 : Int) = (122489331563432077087 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge21 : ((244978663126864154174 : Rat) / ((10 : Rat)^21)) = N3.frac (122489331563432077087) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge15 hBridge7).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
      have hBridge22 : q11EdgeS005G030082TAtanSeries.lo = N3.frac (-2252168343525191772477729121935583449122290725302580834091909462542444080242753549862267332918759531969572519961129196129298635554616377973801379424676151) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfd03c5f8438d300
      have hBridge23 : q11EdgeS005G030082TAtanSeries.hi = N3.frac (-2252168343351803638884736269053872074080955191160471652049787909592053907321244199535602472987796489182604678146641452759531656274435905250348132568880841) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38876dacbe3d7277
      have hInt24 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
      have hInt26 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
      have hInt27 : ((61244665781716038543 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (-2252168343525191772477729121935583449122290725302580834091909462542444080242753549862267332918759531969572519961129196129298635554616377973801379424676151 : Int) * 250000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (4239189133883973307322678676088234424456106545368239299771432874571513673742433021855345827713623695505207834725292097297924326391582042457709261071709519900046634885753 : Int) * 250000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge28 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G030082TAtanSeries.lo) = N3.frac (4239189133883973307322678676088234424456106545368239299771432874571513673742433021855345827713623695505207834725292097297924326391582042457709261071709519900046634885753) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
      have hInt31 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
      have hInt32 : ((122489331563432077087 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (-2252168343351803638884736269053872074080955191160471652049787909592053907321244199535602472987796489182604678146641452759531656274435905250348132568880841 : Int) * 500000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (4239189133900508888336766104266015909065755428236871419073449706777618558805654298032037123770006784088178562852639000106562160964122198802562364032130132290836783324551 : Int) * 500000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge33 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G030082TAtanSeries.hi) = N3.frac (4239189133900508888336766104266015909065755428236871419073449706777618558805654298032037123770006784088178562852639000106562160964122198802562364032130132290836783324551) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
      have hInt35 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
      have hInt36 : (4239189133883973307322678676088234424456106545368239299771432874571513673742433021855345827713623695505207834725292097297924326391582042457709261071709519900046634885753 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (4239189133883973307322678676088234424456106545368239299771432874571513673742433021855345827713623695505207834725292097297924326391582042457709261071709519900046634885753 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge37 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G030082TAtanSeries.lo) = q11EdgeS005G030082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
      have hInt39 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
      have hInt40 : (4239189133900508888336766104266015909065755428236871419073449706777618558805654298032037123770006784088178562852639000106562160964122198802562364032130132290836783324551 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (4239189133900508888336766104266015909065755428236871419073449706777618558805654298032037123770006784088178562852639000106562160964122198802562364032130132290836783324551 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G030082TAtanSeries.hi) = q11EdgeS005G030082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G030082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_da54009578337b63 : q11EdgeS005G030082TAtanPositive.lo = N3.frac (24319558718723012618199505582160503258352362289383579375354943510888072968509368060081083767392456904909558606198533237911101309013648791627992910365428145979519267086969) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce815ce68140a927 : q11EdgeS005G030082TAtanPositive.hi = N3.frac (24319558718739548199304498328123486436739843283583788497480359521008581813485607986922065888483271568350432648047089026919913303820444308831561458377629633238428585450887) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082TAtanPositive_exact : atanP q11EdgeS005G030082TAtanMagnitude = q11EdgeS005G030082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082TAtanMagnitude q11EdgeS005G030082TAtanReduced q11EdgeS005G030082TAtanShifted q11EdgeS005G030082TAtanPositive q11EdgeS005G030082TAtanReduced_exact q11EdgeS005G030082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G030082TAtanMagnitude = N3.frac (2105401017) (500000000) := by simp only [q11EdgeS005G030082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082TAtanShifted.lo = N3.frac (4239189133883973307322678676088234424456106545368239299771432874571513673742433021855345827713623695505207834725292097297924326391582042457709261071709519900046634885753) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6542c5798f3f91fe
  have hBridge3 : q11EdgeS005G030082TAtanShifted.hi = N3.frac (4239189133900508888336766104266015909065755428236871419073449706777618558805654298032037123770006784088178562852639000106562160964122198802562364032130132290836783324551) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d35e72dacd1271f9
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 500000000 < (2105401017 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G030082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) - (4239189133900508888336766104266015909065755428236871419073449706777618558805654298032037123770006784088178562852639000106562160964122198802562364032130132290836783324551 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (24319558718723012618199505582160503258352362289383579375354943510888072968509368060081083767392456904909558606198533237911101309013648791627992910365428145979519267086969 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082TAtanShifted.hi) = N3.frac (24319558718723012618199505582160503258352362289383579375354943510888072968509368060081083767392456904909558606198533237911101309013648791627992910365428145979519267086969) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) - (4239189133883973307322678676088234424456106545368239299771432874571513673742433021855345827713623695505207834725292097297924326391582042457709261071709519900046634885753 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (24319558718739548199304498328123486436739843283583788497480359521008581813485607986922065888483271568350432648047089026919913303820444308831561458377629633238428585450887 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082TAtanShifted.lo) = N3.frac (24319558718739548199304498328123486436739843283583788497480359521008581813485607986922065888483271568350432648047089026919913303820444308831561458377629633238428585450887) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G030082TAtanPositive.lo = N3.frac (24319558718723012618199505582160503258352362289383579375354943510888072968509368060081083767392456904909558606198533237911101309013648791627992910365428145979519267086969) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da54009578337b63
  have hBridge46 : q11EdgeS005G030082TAtanPositive.hi = N3.frac (24319558718739548199304498328123486436739843283583788497480359521008581813485607986922065888483271568350432648047089026919913303820444308831561458377629633238428585450887) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce815ce68140a927
  have hInt47 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (24319558718723012618199505582160503258352362289383579375354943510888072968509368060081083767392456904909558606198533237911101309013648791627992910365428145979519267086969 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (24319558718723012618199505582160503258352362289383579375354943510888072968509368060081083767392456904909558606198533237911101309013648791627992910365428145979519267086969 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082TAtanShifted.hi) = q11EdgeS005G030082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (24319558718739548199304498328123486436739843283583788497480359521008581813485607986922065888483271568350432648047089026919913303820444308831561458377629633238428585450887 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (24319558718739548199304498328123486436739843283583788497480359521008581813485607986922065888483271568350432648047089026919913303820444308831561458377629633238428585450887 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082TAtanShifted.lo) = q11EdgeS005G030082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G030082TAtanValue_exact : atanI q11LiteralS005G030082T = q11EdgeS005G030082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G030082T q11EdgeS005G030082TAtanMagnitude q11EdgeS005G030082TAtanPositive q11EdgeS005G030082TAtanValue q11EdgeS005G030082TAtanMagnitude_exact q11EdgeS005G030082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G030082T = N3.frac (2105401017) (500000000) := by simp only [q11LiteralS005G030082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082TAtanPositive.lo = N3.frac (24319558718723012618199505582160503258352362289383579375354943510888072968509368060081083767392456904909558606198533237911101309013648791627992910365428145979519267086969) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da54009578337b63
  have hBridge3 : q11EdgeS005G030082TAtanPositive.hi = N3.frac (24319558718739548199304498328123486436739843283583788497480359521008581813485607986922065888483271568350432648047089026919913303820444308831561458377629633238428585450887) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce815ce68140a927
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 500000000 ≤ (2105401017 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G030082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((43392181396484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt10 : (1470741109821 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) ≤ (24319558718723012618199505582160503258352362289383579375354943510888072968509368060081083767392456904909558606198533237911101309013648791627992910365428145979519267086969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9506772479568059516655193564966249869114893803766256570876107940074675165343780543031907378752431879936089666075427076412020676086928612424710460402979312747786948050944 rfl
  have hInt11 : (24319558718723012618199505582160503258352362289383579375354943510888072968509368060081083767392456904909558606198533237911101309013648791627992910365428145979519267086969 : Int) * 1099511627776 < ((1470741109821 : Int)+1) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8674291077472279238911228701349150695564941779114535411727622192783489841542534428548755365489345360098742380775645095331068334269246361199123524621020687252213051949055 rfl
  have hBridge12 : (rdn q11EdgeS005G030082TAtanPositive.lo) = N3.frac (1470741109821) 1099511627776 := root129_rdn_cert (1470741109821 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((43392181396484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt14 : ((1470741109823 : Int)-1) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) < (24319558718739548199304498328123486436739843283583788497480359521008581813485607986922065888483271568350432648047089026919913303820444308831561458377629633238428585450887 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9506772619500363635520458408376260097769805328605598697044347868447712163308871038526015956315669524991177267051240922642329412606219419693342840710488305433876273037311 rfl
  have hInt15 : (24319558718739548199304498328123486436739843283583788497480359521008581813485607986922065888483271568350432648047089026919913303820444308831561458377629633238428585450887 : Int) * 1099511627776 ≤ (1470741109823 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8674290937539975120045963857939140466910030254275193285559382264410452843577443933054646787926107715043654779799831249100759597749955553930491144313511694566123726962688 rfl
  have hBridge16 : (rup q11EdgeS005G030082TAtanPositive.hi) = N3.frac (1470741109823) 1099511627776 := root129_rup_cert (1470741109823 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G030082TAtanValue.lo = N3.frac (1470741109821) (1099511627776) := by simp only [q11EdgeS005G030082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G030082TAtanValue.hi = N3.frac (1470741109823) (1099511627776) := by simp only [q11EdgeS005G030082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1470741109821 : Int) * 1099511627776 = (1470741109821 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G030082TAtanPositive.lo) = q11EdgeS005G030082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1470741109823 : Int) * 1099511627776 = (1470741109823 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G030082TAtanPositive.hi) = q11EdgeS005G030082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G030082T : QI := ⟨((1470741109821 : Rat) / 549755813888), ((1470741109823 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082T_exact : smul 2 (atanI q11LiteralS005G030082T) = q11EdgeS005G030082T := by
  exact q11TFromAtan082_exact q11LiteralS005G030082T q11EdgeS005G030082TAtanValue q11EdgeS005G030082T q11EdgeS005G030082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G030082TAtanValue.lo = N3.frac (1470741109821) (1099511627776) := by simp only [q11EdgeS005G030082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G030082TAtanValue.hi = N3.frac (1470741109823) (1099511627776) := by simp only [q11EdgeS005G030082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G030082T.lo = N3.frac (1470741109821) (549755813888) := by simp only [q11EdgeS005G030082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G030082T.hi = N3.frac (1470741109823) (549755813888) := by simp only [q11EdgeS005G030082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1470741109821 : Int) * (549755813888 : Int) = (1470741109821 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G030082TAtanValue.lo) = N3.frac (1470741109821) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1470741109821 : Int) * 549755813888 = (1470741109821 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G030082TAtanValue.lo) = q11EdgeS005G030082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1470741109823 : Int) * (549755813888 : Int) = (1470741109823 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G030082TAtanValue.hi) = N3.frac (1470741109823) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1470741109823 : Int) * 549755813888 = (1470741109823 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G030082TAtanValue.hi) = q11EdgeS005G030082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
