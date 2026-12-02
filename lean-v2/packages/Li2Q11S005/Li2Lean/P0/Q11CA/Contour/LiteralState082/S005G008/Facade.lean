/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G008.Edges08_08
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

def q11EdgeS005G008082PE : List EV := [q11EdgeS005G008082P00, q11EdgeS005G008082P01, q11EdgeS005G008082P02, q11EdgeS005G008082P03, q11EdgeS005G008082P04, q11EdgeS005G008082P05, q11EdgeS005G008082P06, q11EdgeS005G008082P07, q11EdgeS005G008082P08]
def q11EdgeS005G008082FE : List EV := [q11EdgeS005G008082F00, q11EdgeS005G008082F01, q11EdgeS005G008082F02, q11EdgeS005G008082F03, q11EdgeS005G008082F04]
theorem q11EdgeS005G008082PE_exact : q11PEdges q11EdgeS005G008082X q11EdgeS005G008082Y = q11EdgeS005G008082PE := by
  change [edge (q11EdgeS005G008082X - pinnedEdge 0) q11EdgeS005G008082Y, edge (q11EdgeS005G008082X - pinnedEdge 1) q11EdgeS005G008082Y, edge (q11EdgeS005G008082X - pinnedEdge 2) q11EdgeS005G008082Y, edge (q11EdgeS005G008082X - pinnedEdge 3) q11EdgeS005G008082Y, edge (q11EdgeS005G008082X - pinnedEdge 4) q11EdgeS005G008082Y, edge (q11EdgeS005G008082X - pinnedEdge 5) q11EdgeS005G008082Y, edge (q11EdgeS005G008082X - pinnedEdge 6) q11EdgeS005G008082Y, edge (q11EdgeS005G008082X - pinnedEdge 7) q11EdgeS005G008082Y, edge (q11EdgeS005G008082X - pinnedEdge 8) q11EdgeS005G008082Y] = q11EdgeS005G008082PE
  rw [q11EdgeS005G008082P00_exact, q11EdgeS005G008082P01_exact, q11EdgeS005G008082P02_exact, q11EdgeS005G008082P03_exact, q11EdgeS005G008082P04_exact, q11EdgeS005G008082P05_exact, q11EdgeS005G008082P06_exact, q11EdgeS005G008082P07_exact, q11EdgeS005G008082P08_exact]
  rfl
theorem q11EdgeS005G008082FE_exact : q11FEdges q11EdgeS005G008082X q11EdgeS005G008082Y = q11EdgeS005G008082FE := by
  change [edge (q11EdgeS005G008082X + frequencyEdge 0) q11EdgeS005G008082Y, edge (q11EdgeS005G008082X + frequencyEdge 1) q11EdgeS005G008082Y, edge (q11EdgeS005G008082X + frequencyEdge 2) q11EdgeS005G008082Y, edge (q11EdgeS005G008082X + frequencyEdge 3) q11EdgeS005G008082Y, edge (q11EdgeS005G008082X + frequencyEdge 4) q11EdgeS005G008082Y] = q11EdgeS005G008082FE
  rw [q11EdgeS005G008082F00_exact, q11EdgeS005G008082F01_exact, q11EdgeS005G008082F02_exact, q11EdgeS005G008082F03_exact, q11EdgeS005G008082F04_exact]
  rfl
def q11EdgeS005G008082W : QI := ⟨((-116685802285504491012702012217624524830214120824087 : Rat) / 25169719242740507690926080000000000000000000000000), ((-4784117890423913524573348486338485528497112874664673 : Rat) / 1031958488952360815327969280000000000000000000000000)⟩
def q11EdgeS005G008082D : QI := ⟨((528700438607901989386781829212857704804619481 : Rat) / 176120915447869579149306757120000000000000000), ((528700441075796771443196488470535472148515449 : Rat) / 176120915447869579149306757120000000000000000)⟩
theorem q11EdgeS005G008082WCore_exact : q11WIcore q11EdgeS005G008082X q11EdgeS005G008082PE q11EdgeS005G008082FE q11EdgeS005G008082E0 q11EdgeS005G008082E2 q11LiteralS005G008082FS48 = q11EdgeS005G008082W := by
  exact q11WICore082_exact q11EdgeS005G008082X q11EdgeS005G008082PE q11EdgeS005G008082FE q11EdgeS005G008082E0 q11EdgeS005G008082E2 q11LiteralS005G008082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G008082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G008082X = (Li2Lean.P0.Q11Data.N3.frac (2810802925942727440441) (2562896631539764045000)) := by unfold q11EdgeS005G008082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G008082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24940021597) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (49880043195) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G008082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19311032393) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (38622064787) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G008082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (58104891571) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (58104891573) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G008082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (21015761313) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (21015761315) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G008082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (57182002983) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (57182003043) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G008082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (34445115199) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (17222557713) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G008082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7247590159) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (7247590161) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G008082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1050690371) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-525345185) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G008082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-23268980359) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-11634490035) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G008082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (624124733057) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (312062366531) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G008082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (394321962763) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (788643925529) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G008082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (721831370401) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (2887325481611) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G008082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (559624994615) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (559624994813) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G008082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (196662352263) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (6293195272425) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G008082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (311299889463) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (311299889469) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G008082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-111112237425) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-222224474845) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G008082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-19059577837) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-9529788913) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G008082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0032 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((24940021597 : Int) * (549755813888) - (-11634490035) * (137438953472)) * (549755813888) = (111394576423) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (24940021597) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-11634490035) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (111394576423) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((49880043195 : Int) * (1099511627776) - (-23268980359) * (274877906944)) * (1099511627776) = (222789153139) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (49880043195) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-23268980359) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (222789153139) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (111394576423) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (222789153139) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((311299889463 : Int) * (1099511627776) - (-222224474845) * (1099511627776)) * (274877906944) = (133381091077) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (311299889463) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-222224474845) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (133381091077) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((311299889469 : Int) * (549755813888) - (-111112237425) * (1099511627776)) * (1099511627776) = (533524364319) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (311299889469) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-111112237425) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (533524364319) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082E0.g q11EdgeS005G008082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (133381091077) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (533524364319) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((111394576423 : Int) * (274877906944) + (133381091077) * (549755813888)) * (549755813888) = (378156758577) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (111394576423) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (133381091077) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (378156758577) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((222789153139 : Int) * (1099511627776) + (533524364319) * (1099511627776)) * (549755813888) = (378156758729) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (222789153139) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (533524364319) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (378156758729) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082E0.g q11EdgeS005G008082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (378156758577) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (378156758729) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (1343695949156719811624960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((2810802925942727440441 : Int) * (1257187716482548928405104471)) * (1343695949156719811624960000000000000000000000000) = (3533706911948404597530142170936269173305035311711) * (2562896631539764045000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (2810802925942727440441) (2562896631539764045000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3533706911948404597530142170936269173305035311711) (1343695949156719811624960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (2562896631539764045000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (4096633991331462840320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((2810802925942727440441 : Int) * (157148464642155793327314923)) * (4096633991331462840320000000000000000000000000) = (10773496688379969561742555804789491690022756123) * (2562896631539764045000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (2810802925942727440441) (2562896631539764045000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (10773496688379969561742555804789491690022756123) (4096633991331462840320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (2562896631539764045000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (2562896631539764045000) ≤ (2810802925942727440441) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2810802925942727440441) (2562896631539764045000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G008082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3533706911948404597530142170936269173305035311711) (1343695949156719811624960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (10773496688379969561742555804789491690022756123) (4096633991331462840320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0109 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((624124733057 : Int) * (1099511627776) - (311299889469) * (1099511627776)) * (274877906944) = (78206210897) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (624124733057) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (311299889469) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (78206210897) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((312062366531 : Int) * (1099511627776) - (311299889463) * (549755813888)) * (1099511627776) = (312824843599) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (312062366531) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (311299889463) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (312824843599) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F00.g q11EdgeS005G008082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (78206210897) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (312824843599) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (1343695949156719811624960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (1343695949156719811624960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((3533706911948404597530142170936269173305035311711 : Int) * (274877906944) + (78206210897) * (1343695949156719811624960000000000000000000000000)) * (1343695949156719811624960000000000000000000000000) = (3916005256509809185742895082246465096156597811711) * (1343695949156719811624960000000000000000000000000) * (274877906944) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (3533706911948404597530142170936269173305035311711) (1343695949156719811624960000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (78206210897) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (3916005256509809185742895082246465096156597811711) (1343695949156719811624960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (4096633991331462840320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (2048316995665731420160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((10773496688379969561742555804789491690022756123 : Int) * (1099511627776) + (312824843599) * (4096633991331462840320000000000000000000000000)) * (2048316995665731420160000000000000000000000000) = (5969520210919935262616434183240149516276026499) * (4096633991331462840320000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (10773496688379969561742555804789491690022756123) (4096633991331462840320000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (312824843599) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5969520210919935262616434183240149516276026499) (2048316995665731420160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G008082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F00.g q11EdgeS005G008082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3916005256509809185742895082246465096156597811711) (1343695949156719811624960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5969520210919935262616434183240149516276026499) (2048316995665731420160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (1343695949156719811624960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (1343695949156719811624960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((3916005256509809185742895082246465096156597811711 : Int) * (2000000000000000000000) + (1693147180559945309417) * (1343695949156719811624960000000000000000000000000)) * (1343695949156719811624960000000000000000000000000) = (5053542760432069071300825690625421186536721971711) * (1343695949156719811624960000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (3916005256509809185742895082246465096156597811711) (1343695949156719811624960000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5053542760432069071300825690625421186536721971711) (1343695949156719811624960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (2048316995665731420160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (2048316995665731420160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((5969520210919935262616434183240149516276026499 : Int) * (1000000000000000000000) + (846573590279972654709) * (2048316995665731420160000000000000000000000000)) * (2048316995665731420160000000000000000000000000) = (7703571283972160697919181830120537397809466499) * (2048316995665731420160000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (5969520210919935262616434183240149516276026499) (2048316995665731420160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7703571283972160697919181830120537397809466499) (2048316995665731420160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G008082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F00.g q11EdgeS005G008082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5053542760432069071300825690625421186536721971711) (1343695949156719811624960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7703571283972160697919181830120537397809466499) (2048316995665731420160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0166 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((24940021597 : Int) * (274877906944) - (38622064787) * (137438953472)) * (274877906944) = (11257978407) * (137438953472) * (274877906944) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (24940021597) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (38622064787) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (11257978407) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((49880043195 : Int) * (137438953472) - (19311032393) * (274877906944)) * (274877906944) = (11257978409) * (274877906944) * (137438953472) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (49880043195) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (19311032393) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (11257978409) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11257978407) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (11257978409) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (11257978407)) * (8589934592000000000000) = (26268616283) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11257978407) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (26268616283) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (11257978409)) * (25769803776000000000000) = (78805848863) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11257978409) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (78805848863) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26268616283) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (78805848863) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0218 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((19311032393 : Int) * (549755813888) - (58104891573) * (137438953472)) * (549755813888) = (19139237999) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (19311032393) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (58104891573) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (19139237999) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((38622064787 : Int) * (549755813888) - (58104891571) * (274877906944)) * (549755813888) = (19139238003) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (38622064787) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (58104891571) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (19139238003) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19139237999) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (19139238003) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (19139237999)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (19139237999) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (19139238003)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (19139238003) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((58104891571 : Int) * (274877906944) - (21015761315) * (549755813888)) * (549755813888) = (16073368941) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (58104891571) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (21015761315) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (16073368941) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((58104891573 : Int) * (274877906944) - (21015761313) * (549755813888)) * (549755813888) = (16073368947) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (58104891573) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (21015761313) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (16073368947) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16073368941) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (16073368947) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (16073368941)) * (2748779069440000000000) = (23081927080499362691) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (16073368941) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (23081927080499362691) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (16073368947)) * (2748779069440000000000) = (23081927089115575197) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (16073368947) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (23081927089115575197) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23081927080499362691) (2748779069440000000000)), (Li2Lean.P0.Q11Data.N3.frac (23081927089115575197) (2748779069440000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((21015761313 : Int) * (1099511627776) - (57182003043) * (274877906944)) * (1099511627776) = (26881042209) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (21015761313) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (57182003043) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (26881042209) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((21015761315 : Int) * (1099511627776) - (57182002983) * (274877906944)) * (1099511627776) = (26881042277) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (21015761315) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (57182002983) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (26881042277) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26881042209) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (26881042277) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (26881042209)) * (137438953472000000000000) = (1854246536655992778187) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (26881042209) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1854246536655992778187) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (26881042277)) * (412316860416000000000000) = (5562739624039839482533) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (26881042277) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5562739624039839482533) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1854246536655992778187) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5562739624039839482533) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0377 : ((57182002983 : Int) * (549755813888) - (17222557713) * (1099511627776)) * (1099511627776) = (22736887557) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (57182002983) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (17222557713) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (22736887557) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((57182003043 : Int) * (1099511627776) - (34445115199) * (1099511627776)) * (274877906944) = (5684221961) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (57182003043) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (34445115199) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5684221961) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P04.g q11EdgeS005G008082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (22736887557) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (5684221961) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (22736887557)) * (2748779069440000000000) = (39540082859103705403) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (22736887557) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (39540082859103705403) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (5684221961)) * (2061584302080000000000) = (29655062518653544357) * (7500000000) * (274877906944) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (5684221961) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (29655062518653544357) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P04.g q11EdgeS005G008082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (39540082859103705403) (2748779069440000000000)), (Li2Lean.P0.Q11Data.N3.frac (29655062518653544357) (2061584302080000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((34445115199 : Int) * (549755813888) - (7247590161) * (1099511627776)) * (1099511627776) = (19949934877) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (34445115199) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (7247590161) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (19949934877) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((17222557713 : Int) * (549755813888) - (7247590159) * (549755813888)) * (274877906944) = (4987483777) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (17222557713) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (7247590159) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (4987483777) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P05.g q11EdgeS005G008082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19949934877) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4987483777) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (19949934877)) * (103079215104000000000000) = (1604268058696842196687) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (19949934877) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1604268058696842196687) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (4987483777)) * (25769803776000000000000) = (401067019318159562587) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4987483777) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (401067019318159562587) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P05.g q11EdgeS005G008082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1604268058696842196687) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (401067019318159562587) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0478 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((7247590159 : Int) * (137438953472) - (-525345185) * (549755813888)) * (549755813888) = (9348970899) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (7247590159) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-525345185) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (9348970899) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((7247590161 : Int) * (274877906944) - (-1050690371) * (549755813888)) * (549755813888) = (9348970903) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (7247590161) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-1050690371) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (9348970903) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P06.g q11EdgeS005G008082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9348970899) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (9348970903) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (9348970899)) * (17179869184000000000000) = (292155340590633676367) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (9348970899) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (292155340590633676367) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (9348970903)) * (51539607552000000000000) = (876466022146901029097) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (9348970903) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (876466022146901029097) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P06.g q11EdgeS005G008082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (292155340590633676367) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (876466022146901029097) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((-1050690371 : Int) * (549755813888) - (-11634490035) * (274877906944)) * (549755813888) = (9533109293) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-1050690371) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-11634490035) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (9533109293) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-525345185 : Int) * (1099511627776) - (-23268980359) * (137438953472)) * (1099511627776) = (19066218879) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-525345185) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-23268980359) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (19066218879) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P07.g q11EdgeS005G008082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9533109293) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (19066218879) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (9533109293)) * (51539607552000000000000) = (893728996209216890707) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (9533109293) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (893728996209216890707) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (19066218879)) * (34359738368000000000000) = (595819339962394593707) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (19066218879) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (595819339962394593707) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P07.g q11EdgeS005G008082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (893728996209216890707) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (595819339962394593707) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((394321962763 : Int) * (549755813888) - (312062366531) * (274877906944)) * (549755813888) = (476581558995) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (394321962763) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (312062366531) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (476581558995) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((788643925529 : Int) * (1099511627776) - (624124733057) * (549755813888)) * (1099511627776) = (953163118001) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (788643925529) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (624124733057) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (953163118001) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F01.g q11EdgeS005G008082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (476581558995) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (953163118001) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (476581558995)) * (6871947673600000000000) = (4635840385986381831003) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (476581558995) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (4635840385986381831003) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (953163118001)) * (206158430208000000000000) = (139075211581196455478791) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (953163118001) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (139075211581196455478791) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F01.g q11EdgeS005G008082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4635840385986381831003) (6871947673600000000000)), (Li2Lean.P0.Q11Data.N3.frac (139075211581196455478791) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0621 : ((721831370401 : Int) * (549755813888) - (788643925529) * (274877906944)) * (549755813888) = (655018815273) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (721831370401) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (788643925529) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (655018815273) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((2887325481611 : Int) * (274877906944) - (394321962763) * (1099511627776)) * (1099511627776) = (1310037630559) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (2887325481611) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (394321962763) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1310037630559) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F02.g q11EdgeS005G008082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (655018815273) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1310037630559) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (655018815273)) * (54975581388800000000000) = (14237460056461761454871) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (655018815273) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (14237460056461761454871) (54975581388800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (1310037630559)) * (329853488332800000000000) = (85424760339618271007779) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1310037630559) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (85424760339618271007779) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F02.g q11EdgeS005G008082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14237460056461761454871) (54975581388800000000000)), (Li2Lean.P0.Q11Data.N3.frac (85424760339618271007779) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0665 : ((559624994615 : Int) * (1099511627776) - (2887325481611) * (137438953472)) * (1099511627776) = (1589674475309) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (559624994615) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (2887325481611) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1589674475309) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((559624994813 : Int) * (274877906944) - (721831370401) * (137438953472)) * (274877906944) = (397418619225) * (137438953472) * (274877906944) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (559624994813) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (721831370401) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (397418619225) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F03.g q11EdgeS005G008082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1589674475309) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (397418619225) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1589674475309)) * (549755813888000000000000) = (3543668303838631959001) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1589674475309) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3543668303838631959001) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (397418619225)) * (5497558138880000000000) = (35436683073852550941) * (500000000000) * (274877906944) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (397418619225) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (35436683073852550941) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F03.g q11EdgeS005G008082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3543668303838631959001) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (35436683073852550941) (5497558138880000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((196662352263 : Int) * (137438953472) - (559624994813) * (34359738368)) * (137438953472) = (227024414239) * (34359738368) * (137438953472) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (196662352263) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (559624994813) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (227024414239) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((6293195272425 : Int) * (137438953472) - (559624994615) * (1099511627776)) * (1099511627776) = (1816195315505) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (6293195272425) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (559624994615) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1816195315505) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F04.g q11EdgeS005G008082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (227024414239) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (1816195315505) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (227024414239)) * (1) = (0) * (1) * (137438953472) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (227024414239) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1816195315505)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1816195315505) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F04.g q11EdgeS005G008082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (2048316995665731420160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (1024158497832865710080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((378156758577 : Int) * (2048316995665731420160000000000000000000000000) - (7703571283972160697919181830120537397809466499) * (549755813888)) * (1024158497832865710080000000000000000000000000) = (-3147304765157249150409295402235018073294381687) * (549755813888) * (2048316995665731420160000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (378156758577) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (7703571283972160697919181830120537397809466499) (2048316995665731420160000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3147304765157249150409295402235018073294381687) (1024158497832865710080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (1343695949156719811624960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (1343695949156719811624960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((378156758729 : Int) * (1343695949156719811624960000000000000000000000000) - (5053542760432069071300825690625421186536721971711) * (549755813888)) * (1343695949156719811624960000000000000000000000000) = (-4129263849661128897451096058433763166517190721711) * (549755813888) * (1343695949156719811624960000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (378156758729) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (5053542760432069071300825690625421186536721971711) (1343695949156719811624960000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4129263849661128897451096058433763166517190721711) (1343695949156719811624960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082E0.g q11EdgeS005G008082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G008082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F00.g q11EdgeS005G008082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3147304765157249150409295402235018073294381687) (1024158497832865710080000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4129263849661128897451096058433763166517190721711) (1343695949156719811624960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (8589934592000000000000) + (26268616283) * (1)) * (8589934592000000000000) = (26268616283) * (1) * (8589934592000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (26268616283) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (26268616283) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (25769803776000000000000) + (78805848863) * (1)) * (25769803776000000000000) = (78805848863) * (1) * (25769803776000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (78805848863) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (78805848863) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26268616283) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (78805848863) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((26268616283 : Int) * (1) + (0) * (8589934592000000000000)) * (8589934592000000000000) = (26268616283) * (8589934592000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (26268616283) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (26268616283) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((78805848863 : Int) * (1) + (0) * (25769803776000000000000)) * (25769803776000000000000) = (78805848863) * (25769803776000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (78805848863) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (78805848863) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26268616283) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (78805848863) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((26268616283 : Int) * (2748779069440000000000) + (23081927080499362691) * (8589934592000000000000)) * (68719476736000000000000) = (577048177222632997539) * (8589934592000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (26268616283) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (23081927080499362691) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (577048177222632997539) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((78805848863 : Int) * (2748779069440000000000) + (23081927089115575197) * (25769803776000000000000)) * (206158430208000000000000) = (1731144532314114930679) * (25769803776000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (78805848863) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (23081927089115575197) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1731144532314114930679) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (577048177222632997539) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1731144532314114930679) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((577048177222632997539 : Int) * (137438953472000000000000) + (1854246536655992778187) * (68719476736000000000000)) * (27487790694400000000000) = (601668578220251754653) * (68719476736000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (577048177222632997539) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1854246536655992778187) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (601668578220251754653) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((1731144532314114930679 : Int) * (412316860416000000000000) + (5562739624039839482533) * (206158430208000000000000)) * (137438953472000000000000) = (3008342896222689781297) * (206158430208000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (1731144532314114930679) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (5562739624039839482533) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3008342896222689781297) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (601668578220251754653) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (3008342896222689781297) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((601668578220251754653 : Int) * (2748779069440000000000) + (39540082859103705403) * (27487790694400000000000)) * (27487790694400000000000) = (997069406811288808683) * (27487790694400000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (601668578220251754653) (27487790694400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (39540082859103705403) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (997069406811288808683) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((3008342896222689781297 : Int) * (2061584302080000000000) + (29655062518653544357) * (137438953472000000000000)) * (412316860416000000000000) = (14956041192398778215291) * (137438953472000000000000) * (2061584302080000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (3008342896222689781297) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (29655062518653544357) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14956041192398778215291) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P04.g q11EdgeS005G008082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (997069406811288808683) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (14956041192398778215291) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((997069406811288808683 : Int) * (103079215104000000000000) + (1604268058696842196687) * (27487790694400000000000)) * (412316860416000000000000) = (21373113336956700916993) * (27487790694400000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (997069406811288808683) (27487790694400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1604268058696842196687) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (21373113336956700916993) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((14956041192398778215291 : Int) * (25769803776000000000000) + (401067019318159562587) * (412316860416000000000000)) * (137438953472000000000000) = (7124371167163110405561) * (412316860416000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (14956041192398778215291) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (401067019318159562587) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7124371167163110405561) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P04.g q11EdgeS005G008082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P05.g q11EdgeS005G008082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (21373113336956700916993) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7124371167163110405561) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((21373113336956700916993 : Int) * (17179869184000000000000) + (292155340590633676367) * (412316860416000000000000)) * (412316860416000000000000) = (28384841511131909149801) * (412316860416000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (21373113336956700916993) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (292155340590633676367) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (28384841511131909149801) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((7124371167163110405561 : Int) * (51539607552000000000000) + (876466022146901029097) * (137438953472000000000000)) * (412316860416000000000000) = (28384841678664539449459) * (137438953472000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (7124371167163110405561) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (876466022146901029097) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (28384841678664539449459) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P04.g q11EdgeS005G008082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P05.g q11EdgeS005G008082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P06.g q11EdgeS005G008082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (28384841511131909149801) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (28384841678664539449459) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((28384841511131909149801 : Int) * (51539607552000000000000) + (893728996209216890707) * (412316860416000000000000)) * (137438953472000000000000) = (11844891160268548091819) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (28384841511131909149801) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (893728996209216890707) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11844891160268548091819) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((28384841678664539449459 : Int) * (34359738368000000000000) + (595819339962394593707) * (412316860416000000000000)) * (412316860416000000000000) = (35534673758213274573943) * (412316860416000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (28384841678664539449459) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (595819339962394593707) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (35534673758213274573943) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P04.g q11EdgeS005G008082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P05.g q11EdgeS005G008082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P06.g q11EdgeS005G008082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P07.g q11EdgeS005G008082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11844891160268548091819) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (35534673758213274573943) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (11844891160268548091819)) * (68719476736000000000000) = (11844891160268548091819) * (1) * (137438953472000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (11844891160268548091819) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11844891160268548091819) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (35534673758213274573943)) * (206158430208000000000000) = (35534673758213274573943) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (35534673758213274573943) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (35534673758213274573943) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P04.g q11EdgeS005G008082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P05.g q11EdgeS005G008082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P06.g q11EdgeS005G008082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P07.g q11EdgeS005G008082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11844891160268548091819) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (35534673758213274573943) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (1024158497832865710080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (3146214905342563461365760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-3147304765157249150409295402235018073294381687 : Int) * (206158430208000000000000) - (35534673758213274573943) * (1024158497832865710080000000000000000000000000)) * (3146214905342563461365760000000000000000000000000) = (-10210820255699295388238359096942891282399354214339) * (1024158497832865710080000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-3147304765157249150409295402235018073294381687) (1024158497832865710080000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (35534673758213274573943) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-10210820255699295388238359096942891282399354214339) (3146214905342563461365760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (1343695949156719811624960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (42998270373015033971998720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-4129263849661128897451096058433763166517190721711 : Int) * (68719476736000000000000) - (11844891160268548091819) * (1343695949156719811624960000000000000000000000000)) * (42998270373015033971998720000000000000000000000000) = (-139547876698825897502867615023714956203514702704127) * (1343695949156719811624960000000000000000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-4129263849661128897451096058433763166517190721711) (1343695949156719811624960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (11844891160268548091819) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-139547876698825897502867615023714956203514702704127) (42998270373015033971998720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082E0.g q11EdgeS005G008082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G008082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F00.g q11EdgeS005G008082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P04.g q11EdgeS005G008082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P05.g q11EdgeS005G008082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P06.g q11EdgeS005G008082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P07.g q11EdgeS005G008082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-10210820255699295388238359096942891282399354214339) (3146214905342563461365760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-139547876698825897502867615023714956203514702704127) (42998270373015033971998720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (6871947673600000000000) + (4635840385986381831003) * (1)) * (6871947673600000000000) = (4635840385986381831003) * (1) * (6871947673600000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (4635840385986381831003) (6871947673600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4635840385986381831003) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (139075211581196455478791) * (1)) * (206158430208000000000000) = (139075211581196455478791) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (139075211581196455478791) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (139075211581196455478791) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F01.g q11EdgeS005G008082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4635840385986381831003) (6871947673600000000000)), (Li2Lean.P0.Q11Data.N3.frac (139075211581196455478791) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (10995116277760000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((4635840385986381831003 : Int) * (54975581388800000000000) + (14237460056461761454871) * (6871947673600000000000)) * (10995116277760000000000) = (10264836628870563220579) * (6871947673600000000000) * (54975581388800000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (4635840385986381831003) (6871947673600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (14237460056461761454871) (54975581388800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (10264836628870563220579) (10995116277760000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((139075211581196455478791 : Int) * (329853488332800000000000) + (85424760339618271007779) * (206158430208000000000000)) * (1649267441664000000000000) = (1539725494347662998869223) * (206158430208000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (139075211581196455478791) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (85424760339618271007779) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1539725494347662998869223) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F01.g q11EdgeS005G008082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F02.g q11EdgeS005G008082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10264836628870563220579) (10995116277760000000000)), (Li2Lean.P0.Q11Data.N3.frac (1539725494347662998869223) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (10995116277760000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((10264836628870563220579 : Int) * (549755813888000000000000) + (3543668303838631959001) * (10995116277760000000000)) * (549755813888000000000000) = (516785499747366792987951) * (10995116277760000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (10264836628870563220579) (10995116277760000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3543668303838631959001) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (516785499747366792987951) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((1539725494347662998869223 : Int) * (5497558138880000000000) + (35436683073852550941) * (1649267441664000000000000)) * (1649267441664000000000000) = (1550356499269818764151523) * (1649267441664000000000000) * (5497558138880000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (1539725494347662998869223) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (35436683073852550941) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1550356499269818764151523) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F01.g q11EdgeS005G008082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F02.g q11EdgeS005G008082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F03.g q11EdgeS005G008082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (516785499747366792987951) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1550356499269818764151523) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((516785499747366792987951 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (516785499747366792987951) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (516785499747366792987951) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (516785499747366792987951) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((1550356499269818764151523 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (1550356499269818764151523) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (1550356499269818764151523) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1550356499269818764151523) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F01.g q11EdgeS005G008082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F02.g q11EdgeS005G008082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F03.g q11EdgeS005G008082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F04.g q11EdgeS005G008082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (516785499747366792987951) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1550356499269818764151523) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (3146214905342563461365760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (8389906414246835896975360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-10210820255699295388238359096942891282399354214339 : Int) * (1649267441664000000000000) - (1550356499269818764151523) * (3146214905342563461365760000000000000000000000000)) * (8389906414246835896975360000000000000000000000000) = (-35115595491443832032075741908044237428938561108029) * (3146214905342563461365760000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-10210820255699295388238359096942891282399354214339) (3146214905342563461365760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1550356499269818764151523) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-35115595491443832032075741908044237428938561108029) (8389906414246835896975360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (42998270373015033971998720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (343986162984120271775989760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-139547876698825897502867615023714956203514702704127 : Int) * (549755813888000000000000) - (516785499747366792987951) * (42998270373015033971998720000000000000000000000000)) * (343986162984120271775989760000000000000000000000000) = (-1439739414110900133297130182830084656469376166554891) * (42998270373015033971998720000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-139547876698825897502867615023714956203514702704127) (42998270373015033971998720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (516785499747366792987951) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1439739414110900133297130182830084656469376166554891) (343986162984120271775989760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082E0.g q11EdgeS005G008082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G008082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F00.g q11EdgeS005G008082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P04.g q11EdgeS005G008082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P05.g q11EdgeS005G008082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P06.g q11EdgeS005G008082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P07.g q11EdgeS005G008082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F01.g q11EdgeS005G008082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F02.g q11EdgeS005G008082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F03.g q11EdgeS005G008082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F04.g q11EdgeS005G008082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-35115595491443832032075741908044237428938561108029) (8389906414246835896975360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1439739414110900133297130182830084656469376166554891) (343986162984120271775989760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (68719476736) - (-9529788913) * (51539607552000000000000)) * (51539607552000000000000) = (11609355255175458314171) * (51539607552000000000000) * (68719476736) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-9529788913) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (11609355255175458314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (137438953472) - (-19059577837) * (103079215104000000000000)) * (103079215104000000000000) = (23218710518685469454039) * (103079215104000000000000) * (137438953472) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-19059577837) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (23218710518685469454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G008082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11609355255175458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (23218710518685469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (11609355255175458314171)) * (25769803776000000000000) = (11609355255175458314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (11609355255175458314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11609355255175458314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (23218710518685469454039)) * (51539607552000000000000) = (23218710518685469454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (23218710518685469454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (23218710518685469454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G008082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11609355255175458314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (23218710518685469454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (8389906414246835896975360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (25169719242740507690926080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-35115595491443832032075741908044237428938561108029 : Int) * (51539607552000000000000) - (23218710518685469454039) * (8389906414246835896975360000000000000000000000000)) * (25169719242740507690926080000000000000000000000000) = (-116685802285504491012702012217624524830214120824087) * (8389906414246835896975360000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-35115595491443832032075741908044237428938561108029) (8389906414246835896975360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (23218710518685469454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-116685802285504491012702012217624524830214120824087) (25169719242740507690926080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (343986162984120271775989760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (1031958488952360815327969280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-1439739414110900133297130182830084656469376166554891 : Int) * (25769803776000000000000) - (11609355255175458314171) * (343986162984120271775989760000000000000000000000000)) * (1031958488952360815327969280000000000000000000000000) = (-4784117890423913524573348486338485528497112874664673) * (343986162984120271775989760000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-1439739414110900133297130182830084656469376166554891) (343986162984120271775989760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (11609355255175458314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4784117890423913524573348486338485528497112874664673) (1031958488952360815327969280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082E0.g q11EdgeS005G008082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G008082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F00.g q11EdgeS005G008082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P04.g q11EdgeS005G008082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P05.g q11EdgeS005G008082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P06.g q11EdgeS005G008082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P07.g q11EdgeS005G008082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F01.g q11EdgeS005G008082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F02.g q11EdgeS005G008082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F03.g q11EdgeS005G008082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F04.g q11EdgeS005G008082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G008082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-116685802285504491012702012217624524830214120824087) (25169719242740507690926080000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4784117890423913524573348486338485528497112874664673) (1031958488952360815327969280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G008082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-116685802285504491012702012217624524830214120824087) (25169719242740507690926080000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4784117890423913524573348486338485528497112874664673) (1031958488952360815327969280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G008082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082E0.g q11EdgeS005G008082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G008082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F00.g q11EdgeS005G008082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P04.g q11EdgeS005G008082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P05.g q11EdgeS005G008082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P06.g q11EdgeS005G008082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P07.g q11EdgeS005G008082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F01.g q11EdgeS005G008082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F02.g q11EdgeS005G008082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F03.g q11EdgeS005G008082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F04.g q11EdgeS005G008082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G008082FS48.v))) q11EdgeS005G008082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082E0.g q11EdgeS005G008082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G008082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F00.g q11EdgeS005G008082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P00.g q11EdgeS005G008082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P01.g q11EdgeS005G008082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P02.g q11EdgeS005G008082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P03.g q11EdgeS005G008082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P04.g q11EdgeS005G008082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P05.g q11EdgeS005G008082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P06.g q11EdgeS005G008082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082P07.g q11EdgeS005G008082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F01.g q11EdgeS005G008082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F02.g q11EdgeS005G008082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F03.g q11EdgeS005G008082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G008082F04.g q11EdgeS005G008082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G008082FS48.v))) = q11EdgeS005G008082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G008082DCore_exact : q11DIcore q11EdgeS005G008082Xp q11EdgeS005G008082Yp q11EdgeS005G008082PE q11EdgeS005G008082FE q11EdgeS005G008082E0 q11EdgeS005G008082E2 q11LiteralS005G008082FS48 = q11EdgeS005G008082D := by
  refine q11DICore082_exact q11EdgeS005G008082Xp q11EdgeS005G008082Yp q11EdgeS005G008082PE q11EdgeS005G008082FE q11EdgeS005G008082E0 q11EdgeS005G008082E2 q11LiteralS005G008082FS48 q11EdgeGlobals082L11 q11EdgeS005G008082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G008082Xp = N3.frac (-655032809750100000) (512579326307952809) := by simp only [q11EdgeS005G008082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G008082Yp = N3.frac (-2880665724521193261) (102515865261590561800) := by simp only [q11EdgeS005G008082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G008082FS48.c0 = N3.frac (4480967493182094196325246820419899117403416899795092852082976429349829874181708161093360408874495391618527068855074150539932804347396076953124631308770771074859718067238778902317161268285948956766484977932599749899824336087430563641507761514482044201647431810365011033211313499241412831489492501544718833653978278573674064446004551695929191138994634575778104005106669906346705545951552202845008741164078723205394797621615353925942029702857334196995904471593465183755591327740114809146570385179767630077277308136872369960964842770975246875787158130546909034265364483936901411969894113818942469406291136275869220971553525880473486643440364646619984440344749259566165494441480822008878145864633467268315163865488997053771289387720148763434381741502018282111132050150359114778323199959010304924083535961353315615450566243522805625578718414440092843329921) (11709332147971756427378050270133397511616420202701079704198077538143476012512795615696366231840368396806762302162394002592827176342127183036162240519403570896498099970982498669210804490863271187113328094439866100535557438850334446614165904716236091951680779896707296724147780632899664153370798906381591841583880838641938775908283498025019487904923206377099029662062285765446970894169950228330949125449060210290157502478782164943218960160451495206523227432849684320930353881202397206511207139795960775229681277504667421293013320496652415997921797637941953157250160070088043468481465151182132930803445018785418740322545656735934117659852025930519193704168203090509465940938078094188573731394942729814913906860812087782566018971810161126787513190014403599292669706895949695090582024544942249986728346264927205436918668938060749109319006414440092843329921) := by simp only [q11LiteralS005G008082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G008082FS48.c1 = N3.frac (-5599786921172881176732841875742191109664030611989640545211876200932052764980700642926188048545166675079166949071493612529193197720574798296709354014258592267990030956115788597277517977006793461738591560985850615052010956635745323484739909219592157631324984945897687699915883864565334140994906537747307398763070822817078152988456717440686604309130724947824116505485237142314429085890605320760970613729119699300706875408129008716901216365969154165073928176698573583969370436499086137500417697749988746403455798549235479652340677931769894674148704524059415761910020082232202604868203374665532795174185164790281813206137637080940408490371317115172720125751500984462546970544435489886024823499547717699879818798961422522336813535713137708433991669458848980683061334287850352367118905495898484336849363809555798738729229181617274120916390792430957141857158755137492085698089) (6001961583923416903063514999133969912225210406449189546196276837238009296062064426146832982062476244614897460476077341541689613747145109093051085923329082839804160505614066874886850072866697759356928797265164901364138318283991963194878364915921446818857811150310964214647419198205370454378414122701757786760503646242638846469393784481564249832321392786594948792548253663278604064105360244892301903867675894742078675223402199348181433462830683552122035377973664460227167646761968800778127884441880680370689332003959358242801659327165944769847759037161234121400648515839447591016181514118395958655781992859410796954326944657501971033072331483487989048590205460378172198830867154856252884306462640543812777167372623479191979008869452160636374989890512760206897053963231496187250422414800199110642637299764211354128297935907490929526691327762415559427319255137492085698089) := by simp only [q11LiteralS005G008082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G008082FS48.s0 = N3.frac (10818012279368620025268684542980903124945777209773913912382732398784189549713237906242219988753818918383398779228562267361510423095254790597786564878350597830559359688397260287698513267973162569537047625644726915998208598760941272083783470226159090811164610360261884348690114539206381327129267762621221497908579878167084529165786253554172739406713334452261210611987835533154390052572592381267702102186896259913767384517888963457703093362884618903151522561349639955039875604423753535959534830441581990246358771537734823393562630540797440964954669567355365706749132080235044283158153121397752902715662185106482160897241997543903493985785252069026551173064882547956329482404833286407305351492143284520602668630937683190728319782141818614209553275958192212254972486447821345106211229164673876302521242195000227673283667991897825546702307814993136000000000) (11709332147971756427378050270133397511616420202701079704198077538143476012512795615696366231840368396806762302162394002592827176342127183036162240519403570896498099970982498669210804490863271187113328094439866100535557438850334446614165904716236091951680779896707296724147780632899664153370798906381591841583880838641938775908283498025019487904923206377099029662062285765446970894169950228330949125449060210290157502478782164943218960160451495206523227432849684320930353881202397206511207139795960775229681277504667421293013320496652415997921797637941953157250160070088043468481465151182132930803445018785418740322545656735934117659852025930519193704168203090509465940938078094188573731394942729814913906860812087782566018971810161126787513190014403599292669706895949695090582024544942249986728346264927205436918668938060749109319006414440092843329921) := by simp only [q11LiteralS005G008082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G008082FS48.s1 = N3.frac (2160076223736939265204929893023125146051830667967358251750841164554325168444043090056917591654590728849868865850699215968448885921376511981759331269471318654029815226418105303415475138477815097806462015130305970473240569529539340655397345886526549297390041188543462818918102675070892415506505662419041093112290927960627330624654081337722374860248372861633072420804102355198009645941455376510116635167857633717056341235275331851883535026040913013798833744257761955960735753550231123585491005694611368135802778926030019561157062633623552116305469679446615788888933276347048796290220171959359008064305244361213380921549598862273159868367722902099285320693028895011452574261594069497962468900347615711959352039285165464027573560115479933593127320279974110428733936554398383312078631655726965930880211834793253052425426170684074847807055454791305886002289525020163000000000) (6001961583923416903063514999133969912225210406449189546196276837238009296062064426146832982062476244614897460476077341541689613747145109093051085923329082839804160505614066874886850072866697759356928797265164901364138318283991963194878364915921446818857811150310964214647419198205370454378414122701757786760503646242638846469393784481564249832321392786594948792548253663278604064105360244892301903867675894742078675223402199348181433462830683552122035377973664460227167646761968800778127884441880680370689332003959358242801659327165944769847759037161234121400648515839447591016181514118395958655781992859410796954326944657501971033072331483487989048590205460378172198830867154856252884306462640543812777167372623479191979008869452160636374989890512760206897053963231496187250422414800199110642637299764211354128297935907490929526691327762415559427319255137492085698089) := by simp only [q11LiteralS005G008082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G008082FS48.v.lo = N3.frac (-19059577837) (137438953472) := by simp only [q11LiteralS005G008082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G008082FS48.v.hi = N3.frac (-9529788913) (68719476736) := by simp only [q11LiteralS005G008082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G008082FS48.d.lo = N3.frac (72350479649) (274877906944) := by simp only [q11LiteralS005G008082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G008082FS48.d.hi = N3.frac (289401919509) (1099511627776) := by simp only [q11LiteralS005G008082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G008082P00.g.lo = N3.frac (24940021597) (137438953472) := by simp only [q11EdgeS005G008082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G008082P00.g.hi = N3.frac (49880043195) (274877906944) := by simp only [q11EdgeS005G008082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G008082P00.l.lo = N3.frac (24280250287) (68719476736) := by simp only [q11EdgeS005G008082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G008082P00.l.hi = N3.frac (388484004593) (1099511627776) := by simp only [q11EdgeS005G008082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G008082P00.a.lo = N3.frac (700270160669) (1099511627776) := by simp only [q11EdgeS005G008082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G008082P00.a.hi = N3.frac (700270160671) (1099511627776) := by simp only [q11EdgeS005G008082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G008082PE.getD 0 dflt).g.lo = q11EdgeS005G008082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G008082PE.getD 0 dflt).g.lo = N3.frac (24940021597) (137438953472) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G008082PE.getD 0 dflt).g.hi = q11EdgeS005G008082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G008082PE.getD 0 dflt).g.hi = N3.frac (49880043195) (274877906944) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G008082PE.getD 0 dflt).l.lo = q11EdgeS005G008082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G008082PE.getD 0 dflt).l.lo = N3.frac (24280250287) (68719476736) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G008082PE.getD 0 dflt).l.hi = q11EdgeS005G008082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G008082PE.getD 0 dflt).l.hi = N3.frac (388484004593) (1099511627776) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G008082PE.getD 0 dflt).a.lo = q11EdgeS005G008082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G008082PE.getD 0 dflt).a.lo = N3.frac (700270160669) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G008082PE.getD 0 dflt).a.hi = q11EdgeS005G008082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G008082PE.getD 0 dflt).a.hi = N3.frac (700270160671) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (512579326307952809 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-655032809750100000 : Int) * 1 < (0 : Int) * 512579326307952809 := by decide +kernel
  have hBridge38 : q11EdgeS005G008082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-655032809750100000 : Int) * (388484004593 : Int) * (17612091544786957914930675712 : Int) = (-7952180283485110736944040625 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) = N3.frac (-7952180283485110736944040625) (17612091544786957914930675712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1100755721549184869683167232 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-655032809750100000 : Int) * (24280250287 : Int) * (1100755721549184869683167232 : Int) = (-497011267716540060102459375 : Int) * 512579326307952809 * 68719476736 := by decide +kernel
  have hBridge48 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) = N3.frac (-497011267716540060102459375) (1100755721549184869683167232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (102515865261590561800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-2880665724521193261 : Int) * 1 < (0 : Int) * 102515865261590561800 := by decide +kernel
  have hBridge52 : q11EdgeS005G008082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-2880665724521193261 : Int) * (700270160671 : Int) * (112717385886636530655556324556800 : Int) = (-2017244249749898629425112438131 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi) = N3.frac (-2017244249749898629425112438131) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-2880665724521193261 : Int) * (700270160669 : Int) * (112717385886636530655556324556800 : Int) = (-2017244249744137297976070051609 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo) = N3.frac (-2017244249744137297976070051609) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-7952180283485110736944040625 : Int) * 112717385886636530655556324556800 + (-2017244249749898629425112438131 : Int) * 17612091544786957914930675712) * (112717385886636530655556324556800 : Int) = (-52911198064054607345866972438131 : Int) * 17612091544786957914930675712 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) = N3.frac (-52911198064054607345866972438131) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1100755721549184869683167232 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-497011267716540060102459375 : Int) * 112717385886636530655556324556800 + (-2017244249744137297976070051609 : Int) * 1100755721549184869683167232) * (112717385886636530655556324556800 : Int) = (-52911198063917839452467910051609 : Int) * 1100755721549184869683167232 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) = N3.frac (-52911198063917839452467910051609) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G008082P01.g.lo = N3.frac (19311032393) (137438953472) := by simp only [q11EdgeS005G008082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G008082P01.g.hi = N3.frac (38622064787) (274877906944) := by simp only [q11EdgeS005G008082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G008082P01.l.lo = N3.frac (665130003733) (2199023255552) := by simp only [q11EdgeS005G008082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G008082P01.l.hi = N3.frac (665130003735) (2199023255552) := by simp only [q11EdgeS005G008082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G008082P01.a.lo = N3.frac (154635184679) (274877906944) := by simp only [q11EdgeS005G008082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G008082P01.a.hi = N3.frac (309270369359) (549755813888) := by simp only [q11EdgeS005G008082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G008082PE.getD 1 dflt).g.lo = q11EdgeS005G008082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G008082PE.getD 1 dflt).g.lo = N3.frac (19311032393) (137438953472) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G008082PE.getD 1 dflt).g.hi = q11EdgeS005G008082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G008082PE.getD 1 dflt).g.hi = N3.frac (38622064787) (274877906944) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G008082PE.getD 1 dflt).l.lo = q11EdgeS005G008082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G008082PE.getD 1 dflt).l.lo = N3.frac (665130003733) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G008082PE.getD 1 dflt).l.hi = q11EdgeS005G008082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G008082PE.getD 1 dflt).l.hi = N3.frac (665130003735) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G008082PE.getD 1 dflt).a.lo = q11EdgeS005G008082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G008082PE.getD 1 dflt).a.lo = N3.frac (154635184679) (274877906944) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G008082PE.getD 1 dflt).a.hi = q11EdgeS005G008082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G008082PE.getD 1 dflt).a.hi = N3.frac (309270369359) (549755813888) := hBridge89.trans hBridge78
  have hInt91 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-655032809750100000 : Int) * (665130003735 : Int) * (35224183089573915829861351424 : Int) = (-13615061724863486169269484375 : Int) * 512579326307952809 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) = N3.frac (-13615061724863486169269484375) (35224183089573915829861351424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-655032809750100000 : Int) * (665130003733 : Int) * (35224183089573915829861351424 : Int) = (-13615061724822546618660103125 : Int) * 512579326307952809 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) = N3.frac (-13615061724822546618660103125) (35224183089573915829861351424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-2880665724521193261 : Int) * (309270369359 : Int) * (56358692943318265327778162278400 : Int) = (-890904552622480783252891689699 : Int) * 102515865261590561800 * 549755813888 := by decide +kernel
  have hBridge105 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi) = N3.frac (-890904552622480783252891689699) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (28179346471659132663889081139200 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-2880665724521193261 : Int) * (154635184679 : Int) * (28179346471659132663889081139200 : Int) = (-445452276309800058764185248219 : Int) * 102515865261590561800 * 274877906944 := by decide +kernel
  have hBridge110 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo) = N3.frac (-445452276309800058764185248219) (28179346471659132663889081139200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-13615061724863486169269484375 : Int) * 56358692943318265327778162278400 + (-890904552622480783252891689699 : Int) * 35224183089573915829861351424) * (56358692943318265327778162278400 : Int) = (-22675003312404058654084066689699 : Int) * 35224183089573915829861351424 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) = N3.frac (-22675003312404058654084066689699) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (28179346471659132663889081139200 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (28179346471659132663889081139200 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-13615061724822546618660103125 : Int) * 28179346471659132663889081139200 + (-445452276309800058764185248219 : Int) * 35224183089573915829861351424) * (28179346471659132663889081139200 : Int) = (-11337501656167837353692267748219 : Int) * 35224183089573915829861351424 * 28179346471659132663889081139200 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) = N3.frac (-11337501656167837353692267748219) (28179346471659132663889081139200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G008082P02.g.lo = N3.frac (58104891571) (549755813888) := by simp only [q11EdgeS005G008082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G008082P02.g.hi = N3.frac (58104891573) (549755813888) := by simp only [q11EdgeS005G008082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G008082P02.l.lo = N3.frac (140357636883) (549755813888) := by simp only [q11EdgeS005G008082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G008082P02.l.hi = N3.frac (280715273767) (1099511627776) := by simp only [q11EdgeS005G008082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G008082P02.a.lo = N3.frac (264188420099) (549755813888) := by simp only [q11EdgeS005G008082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G008082P02.a.hi = N3.frac (66047105025) (137438953472) := by simp only [q11EdgeS005G008082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G008082PE.getD 2 dflt).g.lo = q11EdgeS005G008082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G008082PE.getD 2 dflt).g.lo = N3.frac (58104891571) (549755813888) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G008082PE.getD 2 dflt).g.hi = q11EdgeS005G008082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G008082PE.getD 2 dflt).g.hi = N3.frac (58104891573) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G008082PE.getD 2 dflt).l.lo = q11EdgeS005G008082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G008082PE.getD 2 dflt).l.lo = N3.frac (140357636883) (549755813888) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G008082PE.getD 2 dflt).l.hi = q11EdgeS005G008082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G008082PE.getD 2 dflt).l.hi = N3.frac (280715273767) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G008082PE.getD 2 dflt).a.lo = q11EdgeS005G008082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G008082PE.getD 2 dflt).a.lo = N3.frac (264188420099) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G008082PE.getD 2 dflt).a.hi = q11EdgeS005G008082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G008082PE.getD 2 dflt).a.hi = N3.frac (66047105025) (137438953472) := hBridge137.trans hBridge126
  have hInt139 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-655032809750100000 : Int) * (280715273767 : Int) * (17612091544786957914930675712 : Int) = (-5746178578605204636113334375 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) = N3.frac (-5746178578605204636113334375) (17612091544786957914930675712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-655032809750100000 : Int) * (140357636883 : Int) * (8806045772393478957465337856 : Int) = (-2873089289292367430404321875 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge148 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) = N3.frac (-2873089289292367430404321875) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (563586929433182653277781622784 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-2880665724521193261 : Int) * (66047105025 : Int) * (563586929433182653277781622784 : Int) = (-7610385265974758765903569461 : Int) * 102515865261590561800 * 137438953472 := by decide +kernel
  have hBridge153 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi) = N3.frac (-7610385265974758765903569461) (563586929433182653277781622784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-2880665724521193261 : Int) * (264188420099 : Int) * (56358692943318265327778162278400 : Int) = (-761038526594595210865835752839 : Int) * 102515865261590561800 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo) = N3.frac (-761038526594595210865835752839) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (563586929433182653277781622784 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (563586929433182653277781622784 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-5746178578605204636113334375 : Int) * 563586929433182653277781622784 + (-7610385265974758765903569461 : Int) * 17612091544786957914930675712) * (563586929433182653277781622784 : Int) = (-191488099781341307121530269461 : Int) * 17612091544786957914930675712 * 563586929433182653277781622784 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) = N3.frac (-191488099781341307121530269461) (563586929433182653277781622784) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-2873089289292367430404321875 : Int) * 56358692943318265327778162278400 + (-761038526594595210865835752839 : Int) * 8806045772393478957465337856) * (56358692943318265327778162278400 : Int) = (-19148809978065746765453495752839 : Int) * 8806045772393478957465337856 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) = N3.frac (-19148809978065746765453495752839) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G008082P03.g.lo = N3.frac (21015761313) (274877906944) := by simp only [q11EdgeS005G008082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G008082P03.g.hi = N3.frac (21015761315) (274877906944) := by simp only [q11EdgeS005G008082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G008082P03.l.lo = N3.frac (58696381637) (274877906944) := by simp only [q11EdgeS005G008082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G008082P03.l.hi = N3.frac (469571053115) (2199023255552) := by simp only [q11EdgeS005G008082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G008082P03.a.lo = N3.frac (429805763075) (1099511627776) := by simp only [q11EdgeS005G008082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G008082P03.a.hi = N3.frac (429805763077) (1099511627776) := by simp only [q11EdgeS005G008082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G008082PE.getD 3 dflt).g.lo = q11EdgeS005G008082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G008082PE.getD 3 dflt).g.lo = N3.frac (21015761313) (274877906944) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G008082PE.getD 3 dflt).g.hi = q11EdgeS005G008082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G008082PE.getD 3 dflt).g.hi = N3.frac (21015761315) (274877906944) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G008082PE.getD 3 dflt).l.lo = q11EdgeS005G008082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G008082PE.getD 3 dflt).l.lo = N3.frac (58696381637) (274877906944) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G008082PE.getD 3 dflt).l.hi = q11EdgeS005G008082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G008082PE.getD 3 dflt).l.hi = N3.frac (469571053115) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G008082PE.getD 3 dflt).a.lo = q11EdgeS005G008082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G008082PE.getD 3 dflt).a.lo = N3.frac (429805763075) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G008082PE.getD 3 dflt).a.hi = q11EdgeS005G008082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G008082PE.getD 3 dflt).a.hi = N3.frac (429805763077) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (859126416818875995850276864 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-655032809750100000 : Int) * (469571053115 : Int) * (859126416818875995850276864 : Int) = (-234439364557341384890671875 : Int) * 512579326307952809 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) = N3.frac (-234439364557341384890671875) (859126416818875995850276864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-655032809750100000 : Int) * (58696381637 : Int) * (4403022886196739478732668928 : Int) = (-1201501743307758881216053125 : Int) * 512579326307952809 * 274877906944 := by decide +kernel
  have hBridge196 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) = N3.frac (-1201501743307758881216053125) (4403022886196739478732668928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-2880665724521193261 : Int) * (429805763077 : Int) * (112717385886636530655556324556800 : Int) = (-1238126729897590540002695024097 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi) = N3.frac (-1238126729897590540002695024097) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (4508695435465461226222252982272 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-2880665724521193261 : Int) * (429805763075 : Int) * (4508695435465461226222252982272 : Int) = (-49525069195673168342146105503 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo) = N3.frac (-49525069195673168342146105503) (4508695435465461226222252982272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (859126416818875995850276864 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-234439364557341384890671875 : Int) * 112717385886636530655556324556800 + (-1238126729897590540002695024097 : Int) * 859126416818875995850276864) * (112717385886636530655556324556800 : Int) = (-31996571359820780237658845024097 : Int) * 859126416818875995850276864 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) = N3.frac (-31996571359820780237658845024097) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (4508695435465461226222252982272 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (4508695435465461226222252982272 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-1201501743307758881216053125 : Int) * 4508695435465461226222252982272 + (-49525069195673168342146105503 : Int) * 4403022886196739478732668928) * (4508695435465461226222252982272 : Int) = (-1279862854342818262707384505503 : Int) * 4403022886196739478732668928 * 4508695435465461226222252982272 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) = N3.frac (-1279862854342818262707384505503) (4508695435465461226222252982272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G008082P04.g.lo = N3.frac (57182002983) (1099511627776) := by simp only [q11EdgeS005G008082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G008082P04.g.hi = N3.frac (57182003043) (1099511627776) := by simp only [q11EdgeS005G008082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G008082P04.l.lo = N3.frac (98404513017) (549755813888) := by simp only [q11EdgeS005G008082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G008082P04.l.hi = N3.frac (24601128275) (137438953472) := by simp only [q11EdgeS005G008082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G008082P04.a.lo = N3.frac (323394453839) (1099511627776) := by simp only [q11EdgeS005G008082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G008082P04.a.hi = N3.frac (323394453841) (1099511627776) := by simp only [q11EdgeS005G008082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G008082PE.getD 4 dflt).g.lo = q11EdgeS005G008082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G008082PE.getD 4 dflt).g.lo = N3.frac (57182002983) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G008082PE.getD 4 dflt).g.hi = q11EdgeS005G008082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G008082PE.getD 4 dflt).g.hi = N3.frac (57182003043) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G008082PE.getD 4 dflt).l.lo = q11EdgeS005G008082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G008082PE.getD 4 dflt).l.lo = N3.frac (98404513017) (549755813888) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G008082PE.getD 4 dflt).l.hi = q11EdgeS005G008082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G008082PE.getD 4 dflt).l.hi = N3.frac (24601128275) (137438953472) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G008082PE.getD 4 dflt).a.lo = q11EdgeS005G008082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G008082PE.getD 4 dflt).a.lo = N3.frac (323394453839) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G008082PE.getD 4 dflt).a.hi = q11EdgeS005G008082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G008082PE.getD 4 dflt).a.hi = N3.frac (323394453841) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (2201511443098369739366334464 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-655032809750100000 : Int) * (24601128275 : Int) * (2201511443098369739366334464 : Int) = (-503579568031121274814921875 : Int) * 512579326307952809 * 137438953472 := by decide +kernel
  have hBridge239 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) = N3.frac (-503579568031121274814921875) (2201511443098369739366334464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-655032809750100000 : Int) * (98404513017 : Int) * (8806045772393478957465337856 : Int) = (-2014318270425493748970365625 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge244 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) = N3.frac (-2014318270425493748970365625) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-2880665724521193261 : Int) * (323394453841 : Int) * (112717385886636530655556324556800 : Int) = (-931591318680019855870704765501 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi) = N3.frac (-931591318680019855870704765501) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-2880665724521193261 : Int) * (323394453839 : Int) * (112717385886636530655556324556800 : Int) = (-931591318674258524421662378979 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo) = N3.frac (-931591318674258524421662378979) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (2201511443098369739366334464 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-503579568031121274814921875 : Int) * 112717385886636530655556324556800 + (-931591318680019855870704765501 : Int) * 2201511443098369739366334464) * (112717385886636530655556324556800 : Int) = (-26714865201873429126394704765501 : Int) * 2201511443098369739366334464 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)) = N3.frac (-26714865201873429126394704765501) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-2014318270425493748970365625 : Int) * 112717385886636530655556324556800 + (-931591318674258524421662378979 : Int) * 8806045772393478957465337856) * (112717385886636530655556324556800 : Int) = (-26714865180120578511242342378979 : Int) * 8806045772393478957465337856 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)) = N3.frac (-26714865180120578511242342378979) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G008082P05.g.lo = N3.frac (34445115199) (1099511627776) := by simp only [q11EdgeS005G008082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G008082P05.g.hi = N3.frac (17222557713) (549755813888) := by simp only [q11EdgeS005G008082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G008082P05.l.lo = N3.frac (337597114681) (2199023255552) := by simp only [q11EdgeS005G008082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G008082P05.l.hi = N3.frac (337597116695) (2199023255552) := by simp only [q11EdgeS005G008082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G008082P05.a.lo = N3.frac (210378772615) (1099511627776) := by simp only [q11EdgeS005G008082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G008082P05.a.hi = N3.frac (210378772617) (1099511627776) := by simp only [q11EdgeS005G008082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G008082PE.getD 5 dflt).g.lo = q11EdgeS005G008082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G008082PE.getD 5 dflt).g.lo = N3.frac (34445115199) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G008082PE.getD 5 dflt).g.hi = q11EdgeS005G008082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G008082PE.getD 5 dflt).g.hi = N3.frac (17222557713) (549755813888) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G008082PE.getD 5 dflt).l.lo = q11EdgeS005G008082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G008082PE.getD 5 dflt).l.lo = N3.frac (337597114681) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G008082PE.getD 5 dflt).l.hi = q11EdgeS005G008082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G008082PE.getD 5 dflt).l.hi = N3.frac (337597116695) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G008082PE.getD 5 dflt).a.lo = q11EdgeS005G008082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G008082PE.getD 5 dflt).a.lo = N3.frac (210378772615) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G008082PE.getD 5 dflt).a.hi = q11EdgeS005G008082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G008082PE.getD 5 dflt).a.hi = N3.frac (210378772617) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-655032809750100000 : Int) * (337597116695 : Int) * (35224183089573915829861351424 : Int) = (-6910537122258070108997484375 : Int) * 512579326307952809 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) = N3.frac (-6910537122258070108997484375) (35224183089573915829861351424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-655032809750100000 : Int) * (337597114681 : Int) * (35224183089573915829861351424 : Int) = (-6910537081031942645350565625 : Int) * 512579326307952809 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) = N3.frac (-6910537081031942645350565625) (35224183089573915829861351424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-2880665724521193261 : Int) * (210378772617 : Int) * (112717385886636530655556324556800 : Int) = (-606030919444629678253431734037 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi) = N3.frac (-606030919444629678253431734037) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-2880665724521193261 : Int) * (210378772615 : Int) * (22543477177327306131111264911360 : Int) = (-121206183887773669360877869503 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo) = N3.frac (-121206183887773669360877869503) (22543477177327306131111264911360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-6910537122258070108997484375 : Int) * 112717385886636530655556324556800 + (-606030919444629678253431734037 : Int) * 35224183089573915829861351424) * (112717385886636530655556324556800 : Int) = (-22719749710670454027045381734037 : Int) * 35224183089573915829861351424 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi)) = N3.frac (-22719749710670454027045381734037) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-6910537081031942645350565625 : Int) * 22543477177327306131111264911360 + (-121206183887773669360877869503 : Int) * 35224183089573915829861351424) * (22543477177327306131111264911360 : Int) = (-4543949915748216962385239869503 : Int) * 35224183089573915829861351424 * 22543477177327306131111264911360 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo)) = N3.frac (-4543949915748216962385239869503) (22543477177327306131111264911360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G008082P06.g.lo = N3.frac (7247590159) (549755813888) := by simp only [q11EdgeS005G008082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G008082P06.g.hi = N3.frac (7247590161) (549755813888) := by simp only [q11EdgeS005G008082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G008082P06.l.lo = N3.frac (76229833559) (549755813888) := by simp only [q11EdgeS005G008082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G008082P06.l.hi = N3.frac (304919334267) (2199023255552) := by simp only [q11EdgeS005G008082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G008082P06.a.lo = N3.frac (2896683561) (34359738368) := by simp only [q11EdgeS005G008082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G008082P06.a.hi = N3.frac (46346936977) (549755813888) := by simp only [q11EdgeS005G008082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G008082PE.getD 6 dflt).g.lo = q11EdgeS005G008082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G008082PE.getD 6 dflt).g.lo = N3.frac (7247590159) (549755813888) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G008082PE.getD 6 dflt).g.hi = q11EdgeS005G008082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G008082PE.getD 6 dflt).g.hi = N3.frac (7247590161) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G008082PE.getD 6 dflt).l.lo = q11EdgeS005G008082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G008082PE.getD 6 dflt).l.lo = N3.frac (76229833559) (549755813888) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G008082PE.getD 6 dflt).l.hi = q11EdgeS005G008082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G008082PE.getD 6 dflt).l.hi = N3.frac (304919334267) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G008082PE.getD 6 dflt).a.lo = q11EdgeS005G008082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G008082PE.getD 6 dflt).a.lo = N3.frac (2896683561) (34359738368) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G008082PE.getD 6 dflt).a.hi = q11EdgeS005G008082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G008082PE.getD 6 dflt).a.hi = N3.frac (46346936977) (549755813888) := hBridge329.trans hBridge318
  have hInt331 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-655032809750100000 : Int) * (304919334267 : Int) * (35224183089573915829861351424 : Int) = (-6241630258501342457396146875 : Int) * 512579326307952809 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) = N3.frac (-6241630258501342457396146875) (35224183089573915829861351424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-655032809750100000 : Int) * (76229833559 : Int) * (8806045772393478957465337856 : Int) = (-1560407564466694855737684375 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge340 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) = N3.frac (-1560407564466694855737684375) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (1374602266910201593360442982400 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-2880665724521193261 : Int) * (46346936977 : Int) * (1374602266910201593360442982400 : Int) = (-3256342263077750916302539317 : Int) * 102515865261590561800 * 549755813888 := by decide +kernel
  have hBridge345 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi) = N3.frac (-3256342263077750916302539317) (1374602266910201593360442982400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (3522418308957391582986135142400 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-2880665724521193261 : Int) * (2896683561 : Int) * (3522418308957391582986135142400 : Int) = (-8344377048956695115242682421 : Int) * 102515865261590561800 * 34359738368 := by decide +kernel
  have hBridge350 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo) = N3.frac (-8344377048956695115242682421) (3522418308957391582986135142400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (1374602266910201593360442982400 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-6241630258501342457396146875 : Int) * 1374602266910201593360442982400 + (-3256342263077750916302539317 : Int) * 35224183089573915829861351424) * (56358692943318265327778162278400 : Int) = (-10120118446388335719402239111997 : Int) * 35224183089573915829861351424 * 1374602266910201593360442982400 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi)) = N3.frac (-10120118446388335719402239111997) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (3522418308957391582986135142400 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (3522418308957391582986135142400 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-1560407564466694855737684375 : Int) * 3522418308957391582986135142400 + (-8344377048956695115242682421 : Int) * 8806045772393478957465337856) * (3522418308957391582986135142400 : Int) = (-632507402835634637410316432421 : Int) * 8806045772393478957465337856 * 3522418308957391582986135142400 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo)) = N3.frac (-632507402835634637410316432421) (3522418308957391582986135142400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G008082P07.g.lo = N3.frac (-1050690371) (274877906944) := by simp only [q11EdgeS005G008082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G008082P07.g.hi = N3.frac (-525345185) (137438953472) := by simp only [q11EdgeS005G008082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G008082P07.l.lo = N3.frac (297766046223) (2199023255552) := by simp only [q11EdgeS005G008082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G008082P07.l.hi = N3.frac (148883023123) (1099511627776) := by simp only [q11EdgeS005G008082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G008082P07.a.lo = N3.frac (-27150563635) (1099511627776) := by simp only [q11EdgeS005G008082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G008082P07.a.hi = N3.frac (-27150563633) (1099511627776) := by simp only [q11EdgeS005G008082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G008082PE.getD 7 dflt).g.lo = q11EdgeS005G008082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G008082PE.getD 7 dflt).g.lo = N3.frac (-1050690371) (274877906944) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G008082PE.getD 7 dflt).g.hi = q11EdgeS005G008082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G008082PE.getD 7 dflt).g.hi = N3.frac (-525345185) (137438953472) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G008082PE.getD 7 dflt).l.lo = q11EdgeS005G008082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G008082PE.getD 7 dflt).l.lo = N3.frac (297766046223) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G008082PE.getD 7 dflt).l.hi = q11EdgeS005G008082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G008082PE.getD 7 dflt).l.hi = N3.frac (148883023123) (1099511627776) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G008082PE.getD 7 dflt).a.lo = q11EdgeS005G008082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G008082PE.getD 7 dflt).a.lo = N3.frac (-27150563635) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G008082PE.getD 7 dflt).a.hi = q11EdgeS005G008082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G008082PE.getD 7 dflt).a.hi = N3.frac (-27150563633) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-655032809750100000 : Int) * (148883023123 : Int) * (17612091544786957914930675712 : Int) = (-3047602030010868692236321875 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge383 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) = N3.frac (-3047602030010868692236321875) (17612091544786957914930675712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-655032809750100000 : Int) * (297766046223 : Int) * (35224183089573915829861351424 : Int) = (-6095204059550932552464759375 : Int) * 512579326307952809 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) = N3.frac (-6095204059550932552464759375) (35224183089573915829861351424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-2880665724521193261 : Int) * (-27150563633 : Int) * (112717385886636530655556324556800 : Int) = (78211698059014706089871277213 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi) = N3.frac (78211698059014706089871277213) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-2880665724521193261 : Int) * (-27150563635 : Int) * (22543477177327306131111264911360 : Int) = (15642339612955207507782732747 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo) = N3.frac (15642339612955207507782732747) (22543477177327306131111264911360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-3047602030010868692236321875 : Int) * 112717385886636530655556324556800 + (78211698059014706089871277213 : Int) * 17612091544786957914930675712) * (112717385886636530655556324556800 : Int) = (-19426441294010544924222588722787 : Int) * 17612091544786957914930675712 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi)) = N3.frac (-19426441294010544924222588722787) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-6095204059550932552464759375 : Int) * 22543477177327306131111264911360 + (15642339612955207507782732747 : Int) * 35224183089573915829861351424) * (22543477177327306131111264911360 : Int) = (-3885288258499641626069663267253 : Int) * 35224183089573915829861351424 * 22543477177327306131111264911360 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo)) = N3.frac (-3885288258499641626069663267253) (22543477177327306131111264911360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G008082P08.g.lo = N3.frac (-23268980359) (1099511627776) := by simp only [q11EdgeS005G008082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G008082P08.g.hi = N3.frac (-11634490035) (549755813888) := by simp only [q11EdgeS005G008082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G008082P08.l.lo = N3.frac (316634712789) (2199023255552) := by simp only [q11EdgeS005G008082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G008082P08.l.hi = N3.frac (316634716509) (2199023255552) := by simp only [q11EdgeS005G008082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G008082P08.a.lo = N3.frac (-73177854825) (549755813888) := by simp only [q11EdgeS005G008082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G008082P08.a.hi = N3.frac (-9147231853) (68719476736) := by simp only [q11EdgeS005G008082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G008082PE.getD 8 dflt).g.lo = q11EdgeS005G008082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G008082PE.getD 8 dflt).g.lo = N3.frac (-23268980359) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G008082PE.getD 8 dflt).g.hi = q11EdgeS005G008082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G008082PE.getD 8 dflt).g.hi = N3.frac (-11634490035) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G008082PE.getD 8 dflt).l.lo = q11EdgeS005G008082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G008082PE.getD 8 dflt).l.lo = N3.frac (316634712789) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G008082PE.getD 8 dflt).l.hi = q11EdgeS005G008082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G008082PE.getD 8 dflt).l.hi = N3.frac (316634716509) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G008082PE.getD 8 dflt).a.lo = q11EdgeS005G008082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G008082PE.getD 8 dflt).a.lo = N3.frac (-73177854825) (549755813888) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G008082PE.getD 8 dflt).a.hi = q11EdgeS005G008082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G008082PE.getD 8 dflt).a.hi = N3.frac (-9147231853) (68719476736) := hBridge425.trans hBridge414
  have hInt427 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-655032809750100000 : Int) * (316634716509 : Int) * (35224183089573915829861351424 : Int) = (-6481441500603645144825028125 : Int) * 512579326307952809 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) = N3.frac (-6481441500603645144825028125) (35224183089573915829861351424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-655032809750100000 : Int) * (316634712789 : Int) * (35224183089573915829861351424 : Int) = (-6481441424456081011375903125 : Int) * 512579326307952809 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) = N3.frac (-6481441424456081011375903125) (35224183089573915829861351424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (7044836617914783165972270284800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-2880665724521193261 : Int) * (-9147231853 : Int) * (7044836617914783165972270284800 : Int) = (26350117273185582170588142633 : Int) * 102515865261590561800 * 68719476736 := by decide +kernel
  have hBridge441 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi) = N3.frac (26350117273185582170588142633) (7044836617914783165972270284800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (2254347717732730613111126491136 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-2880665724521193261 : Int) * (-73177854825 : Int) * (2254347717732730613111126491136 : Int) = (8432037527534612923569053373 : Int) * 102515865261590561800 * 549755813888 := by decide +kernel
  have hBridge446 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo) = N3.frac (8432037527534612923569053373) (2254347717732730613111126491136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (7044836617914783165972270284800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (7044836617914783165972270284800 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-6481441500603645144825028125 : Int) * 7044836617914783165972270284800 + (26350117273185582170588142633 : Int) * 35224183089573915829861351424) * (7044836617914783165972270284800 : Int) = (-1269938182847543446794417482367 : Int) * 35224183089573915829861351424 * 7044836617914783165972270284800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi)) = N3.frac (-1269938182847543446794417482367) (7044836617914783165972270284800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (2254347717732730613111126491136 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (2254347717732730613111126491136 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-6481441424456081011375903125 : Int) * 2254347717732730613111126491136 + (8432037527534612923569053373 : Int) * 35224183089573915829861351424) * (2254347717732730613111126491136 : Int) = (-406380213637654571804488746627 : Int) * 35224183089573915829861351424 * 2254347717732730613111126491136 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo)) = N3.frac (-406380213637654571804488746627) (2254347717732730613111126491136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G008082F00.g.lo = N3.frac (624124733057) (1099511627776) := by simp only [q11EdgeS005G008082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G008082F00.g.hi = N3.frac (312062366531) (549755813888) := by simp only [q11EdgeS005G008082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G008082F00.l.lo = N3.frac (371252811515) (549755813888) := by simp only [q11EdgeS005G008082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G008082F00.l.hi = N3.frac (742505623031) (1099511627776) := by simp only [q11EdgeS005G008082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G008082F00.a.lo = N3.frac (521627215875) (549755813888) := by simp only [q11EdgeS005G008082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G008082F00.a.hi = N3.frac (130406803969) (137438953472) := by simp only [q11EdgeS005G008082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G008082FE.getD 0 dflt).g.lo = q11EdgeS005G008082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G008082FE.getD 0 dflt).g.lo = N3.frac (624124733057) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G008082FE.getD 0 dflt).g.hi = q11EdgeS005G008082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G008082FE.getD 0 dflt).g.hi = N3.frac (312062366531) (549755813888) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G008082FE.getD 0 dflt).l.lo = q11EdgeS005G008082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G008082FE.getD 0 dflt).l.lo = N3.frac (371252811515) (549755813888) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G008082FE.getD 0 dflt).l.hi = q11EdgeS005G008082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G008082FE.getD 0 dflt).l.hi = N3.frac (742505623031) (1099511627776) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G008082FE.getD 0 dflt).a.lo = q11EdgeS005G008082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G008082FE.getD 0 dflt).a.lo = N3.frac (521627215875) (549755813888) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G008082FE.getD 0 dflt).a.hi = q11EdgeS005G008082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G008082FE.getD 0 dflt).a.hi = N3.frac (130406803969) (137438953472) := hBridge473.trans hBridge462
  have hInt475 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-655032809750100000 : Int) * (742505623031 : Int) * (17612091544786957914930675712 : Int) = (-15198923265913890372329784375 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge479 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) = N3.frac (-15198923265913890372329784375) (17612091544786957914930675712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-655032809750100000 : Int) * (371252811515 : Int) * (8806045772393478957465337856 : Int) = (-7599461632946710298512546875 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge484 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) = N3.frac (-7599461632946710298512546875) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-2880665724521193261 : Int) * (130406803969 : Int) * (14089673235829566331944540569600 : Int) = (-375658410437852605973190852909 : Int) * 102515865261590561800 * 137438953472 := by decide +kernel
  have hBridge489 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi) = N3.frac (-375658410437852605973190852909) (14089673235829566331944540569600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (2254347717732730613111126491136 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-2880665724521193261 : Int) * (521627215875 : Int) * (2254347717732730613111126491136 : Int) = (-60105345669941190326729688735 : Int) * 102515865261590561800 * 549755813888 := by decide +kernel
  have hBridge494 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo) = N3.frac (-60105345669941190326729688735) (2254347717732730613111126491136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-15198923265913890372329784375 : Int) * 14089673235829566331944540569600 + (-375658410437852605973190852909 : Int) * 17612091544786957914930675712) * (14089673235829566331944540569600 : Int) = (-12534797023168964903837018352909 : Int) * 17612091544786957914930675712 * 14089673235829566331944540569600 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi)) = N3.frac (-12534797023168964903837018352909) (14089673235829566331944540569600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (2254347717732730613111126491136 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (2254347717732730613111126491136 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-7599461632946710298512546875 : Int) * 2254347717732730613111126491136 + (-60105345669941190326729688735 : Int) * 8806045772393478957465337856) * (2254347717732730613111126491136 : Int) = (-2005567523704299026745941688735 : Int) * 8806045772393478957465337856 * 2254347717732730613111126491136 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo)) = N3.frac (-2005567523704299026745941688735) (2254347717732730613111126491136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G008082F01.g.lo = N3.frac (394321962763) (274877906944) := by simp only [q11EdgeS005G008082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G008082F01.g.hi = N3.frac (788643925529) (549755813888) := by simp only [q11EdgeS005G008082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G008082F01.l.lo = N3.frac (573415676027) (549755813888) := by simp only [q11EdgeS005G008082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G008082F01.l.hi = N3.frac (1146831352055) (1099511627776) := by simp only [q11EdgeS005G008082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G008082F01.a.lo = N3.frac (635305470171) (549755813888) := by simp only [q11EdgeS005G008082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G008082F01.a.hi = N3.frac (158826367543) (137438953472) := by simp only [q11EdgeS005G008082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G008082FE.getD 1 dflt).g.lo = q11EdgeS005G008082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G008082FE.getD 1 dflt).g.lo = N3.frac (394321962763) (274877906944) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G008082FE.getD 1 dflt).g.hi = q11EdgeS005G008082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G008082FE.getD 1 dflt).g.hi = N3.frac (788643925529) (549755813888) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G008082FE.getD 1 dflt).l.lo = q11EdgeS005G008082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G008082FE.getD 1 dflt).l.lo = N3.frac (573415676027) (549755813888) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G008082FE.getD 1 dflt).l.hi = q11EdgeS005G008082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G008082FE.getD 1 dflt).l.hi = N3.frac (1146831352055) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G008082FE.getD 1 dflt).a.lo = q11EdgeS005G008082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G008082FE.getD 1 dflt).a.lo = N3.frac (635305470171) (549755813888) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G008082FE.getD 1 dflt).a.hi = q11EdgeS005G008082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G008082FE.getD 1 dflt).a.hi = N3.frac (158826367543) (137438953472) := hBridge521.trans hBridge510
  have hInt523 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-655032809750100000 : Int) * (1146831352055 : Int) * (17612091544786957914930675712 : Int) = (-23475380088940399052232984375 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) = N3.frac (-23475380088940399052232984375) (17612091544786957914930675712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-655032809750100000 : Int) * (573415676027 : Int) * (8806045772393478957465337856 : Int) = (-11737690044459964638464146875 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge532 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) = N3.frac (-11737690044459964638464146875) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-2880665724521193261 : Int) * (158826367543 : Int) * (14089673235829566331944540569600 : Int) = (-457525673131325428564520727723 : Int) * 102515865261590561800 * 137438953472 := by decide +kernel
  have hBridge537 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi) = N3.frac (-457525673131325428564520727723) (14089673235829566331944540569600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-2880665724521193261 : Int) * (635305470171 : Int) * (56358692943318265327778162278400 : Int) = (-1830102692522421048533561717631 : Int) * 102515865261590561800 * 549755813888 := by decide +kernel
  have hBridge542 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo) = N3.frac (-1830102692522421048533561717631) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-23475380088940399052232984375 : Int) * 14089673235829566331944540569600 + (-457525673131325428564520727723 : Int) * 17612091544786957914930675712) * (14089673235829566331944540569600 : Int) = (-19237829744283644670350908227723 : Int) * 17612091544786957914930675712 * 14089673235829566331944540569600 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi)) = N3.frac (-19237829744283644670350908227723) (14089673235829566331944540569600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-11737690044459964638464146875 : Int) * 56358692943318265327778162278400 + (-1830102692522421048533561717631 : Int) * 8806045772393478957465337856) * (56358692943318265327778162278400 : Int) = (-76951318977066194734704101717631 : Int) * 8806045772393478957465337856 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo)) = N3.frac (-76951318977066194734704101717631) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G008082F02.g.lo = N3.frac (721831370401) (274877906944) := by simp only [q11EdgeS005G008082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G008082F02.g.hi = N3.frac (2887325481611) (1099511627776) := by simp only [q11EdgeS005G008082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G008082F02.l.lo = N3.frac (730220008933) (549755813888) := by simp only [q11EdgeS005G008082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G008082F02.l.hi = N3.frac (1460440017867) (1099511627776) := by simp only [q11EdgeS005G008082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G008082F02.a.lo = N3.frac (694167101983) (549755813888) := by simp only [q11EdgeS005G008082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G008082F02.a.hi = N3.frac (21692721937) (17179869184) := by simp only [q11EdgeS005G008082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G008082FE.getD 2 dflt).g.lo = q11EdgeS005G008082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G008082FE.getD 2 dflt).g.lo = N3.frac (721831370401) (274877906944) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G008082FE.getD 2 dflt).g.hi = q11EdgeS005G008082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G008082FE.getD 2 dflt).g.hi = N3.frac (2887325481611) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G008082FE.getD 2 dflt).l.lo = q11EdgeS005G008082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G008082FE.getD 2 dflt).l.lo = N3.frac (730220008933) (549755813888) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G008082FE.getD 2 dflt).l.hi = q11EdgeS005G008082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G008082FE.getD 2 dflt).l.hi = N3.frac (1460440017867) (1099511627776) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G008082FE.getD 2 dflt).a.lo = q11EdgeS005G008082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G008082FE.getD 2 dflt).a.lo = N3.frac (694167101983) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G008082FE.getD 2 dflt).a.hi = q11EdgeS005G008082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G008082FE.getD 2 dflt).a.hi = N3.frac (21692721937) (17179869184) := hBridge569.trans hBridge558
  have hInt571 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-655032809750100000 : Int) * (1460440017867 : Int) * (17612091544786957914930675712 : Int) = (-29894879011715851743907396875 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge575 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) = N3.frac (-29894879011715851743907396875) (17612091544786957914930675712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-655032809750100000 : Int) * (730220008933 : Int) * (8806045772393478957465337856 : Int) = (-14947439505847690984301353125 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge580 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) = N3.frac (-14947439505847690984301353125) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (1761209154478695791493067571200 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-2880665724521193261 : Int) * (21692721937 : Int) * (1761209154478695791493067571200 : Int) = (-62489480555484887874311266557 : Int) * 102515865261590561800 * 17179869184 := by decide +kernel
  have hBridge585 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi) = N3.frac (-62489480555484887874311266557) (1761209154478695791493067571200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-2880665724521193261 : Int) * (694167101983 : Int) * (56358692943318265327778162278400 : Int) = (-1999663377772635746253439336563 : Int) * 102515865261590561800 * 549755813888 := by decide +kernel
  have hBridge590 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo) = N3.frac (-1999663377772635746253439336563) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (1761209154478695791493067571200 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (1761209154478695791493067571200 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-29894879011715851743907396875 : Int) * 1761209154478695791493067571200 + (-62489480555484887874311266557 : Int) * 17612091544786957914930675712) * (1761209154478695791493067571200 : Int) = (-3051977381727070062265050954057 : Int) * 17612091544786957914930675712 * 1761209154478695791493067571200 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi)) = N3.frac (-3051977381727070062265050954057) (1761209154478695791493067571200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-14947439505847690984301353125 : Int) * 56358692943318265327778162278400 + (-1999663377772635746253439336563 : Int) * 8806045772393478957465337856) * (56358692943318265327778162278400 : Int) = (-97663276215197858045782099336563 : Int) * 8806045772393478957465337856 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo)) = N3.frac (-97663276215197858045782099336563) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G008082F03.g.lo = N3.frac (559624994615) (137438953472) := by simp only [q11EdgeS005G008082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G008082F03.g.hi = N3.frac (559624994813) (137438953472) := by simp only [q11EdgeS005G008082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G008082F03.l.lo = N3.frac (3420417806579) (2199023255552) := by simp only [q11EdgeS005G008082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G008082F03.l.hi = N3.frac (3420417807267) (2199023255552) := by simp only [q11EdgeS005G008082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G008082F03.a.lo = N3.frac (729385665203) (549755813888) := by simp only [q11EdgeS005G008082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G008082F03.a.hi = N3.frac (182346416301) (137438953472) := by simp only [q11EdgeS005G008082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G008082FE.getD 3 dflt).g.lo = q11EdgeS005G008082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G008082FE.getD 3 dflt).g.lo = N3.frac (559624994615) (137438953472) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G008082FE.getD 3 dflt).g.hi = q11EdgeS005G008082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G008082FE.getD 3 dflt).g.hi = N3.frac (559624994813) (137438953472) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G008082FE.getD 3 dflt).l.lo = q11EdgeS005G008082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G008082FE.getD 3 dflt).l.lo = N3.frac (3420417806579) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G008082FE.getD 3 dflt).l.hi = q11EdgeS005G008082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G008082FE.getD 3 dflt).l.hi = N3.frac (3420417807267) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G008082FE.getD 3 dflt).a.lo = q11EdgeS005G008082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G008082FE.getD 3 dflt).a.lo = N3.frac (729385665203) (549755813888) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G008082FE.getD 3 dflt).a.hi = q11EdgeS005G008082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G008082FE.getD 3 dflt).a.hi = N3.frac (182346416301) (137438953472) := hBridge617.trans hBridge606
  have hInt619 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-655032809750100000 : Int) * (3420417807267 : Int) * (35224183089573915829861351424 : Int) = (-70015183962918094382311771875 : Int) * 512579326307952809 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) = N3.frac (-70015183962918094382311771875) (35224183089573915829861351424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-655032809750100000 : Int) * (3420417806579 : Int) * (35224183089573915829861351424 : Int) = (-70015183948834888972684621875 : Int) * 512579326307952809 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) = N3.frac (-70015183948834888972684621875) (35224183089573915829861351424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-2880665724521193261 : Int) * (182346416301 : Int) * (14089673235829566331944540569600 : Int) = (-525279071427563290267581747561 : Int) * 102515865261590561800 * 137438953472 := by decide +kernel
  have hBridge633 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi) = N3.frac (-525279071427563290267581747561) (14089673235829566331944540569600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-2880665724521193261 : Int) * (729385665203 : Int) * (56358692943318265327778162278400 : Int) = (-2101116285707372495345805796983 : Int) * 102515865261590561800 * 549755813888 := by decide +kernel
  have hBridge638 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo) = N3.frac (-2101116285707372495345805796983) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-70015183962918094382311771875 : Int) * 14089673235829566331944540569600 + (-525279071427563290267581747561 : Int) * 35224183089573915829861351424) * (14089673235829566331944540569600 : Int) = (-28531352656594801043192290497561 : Int) * 35224183089573915829861351424 * 14089673235829566331944540569600 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi)) = N3.frac (-28531352656594801043192290497561) (14089673235829566331944540569600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (35224183089573915829861351424 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-70015183948834888972684621875 : Int) * 56358692943318265327778162278400 + (-2101116285707372495345805796983 : Int) * 35224183089573915829861351424) * (56358692943318265327778162278400 : Int) = (-114125410603843194851641200796983 : Int) * 35224183089573915829861351424 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo)) = N3.frac (-114125410603843194851641200796983) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G008082F04.g.lo = N3.frac (196662352263) (34359738368) := by simp only [q11EdgeS005G008082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G008082F04.g.hi = N3.frac (6293195272425) (1099511627776) := by simp only [q11EdgeS005G008082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G008082F04.l.lo = N3.frac (958043719749) (549755813888) := by simp only [q11EdgeS005G008082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G008082F04.l.hi = N3.frac (1916087439499) (1099511627776) := by simp only [q11EdgeS005G008082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G008082F04.a.lo = N3.frac (1505293356521) (1099511627776) := by simp only [q11EdgeS005G008082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G008082F04.a.hi = N3.frac (1505293356523) (1099511627776) := by simp only [q11EdgeS005G008082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G008082FE.getD 4 dflt).g.lo = q11EdgeS005G008082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G008082FE.getD 4 dflt).g.lo = N3.frac (196662352263) (34359738368) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G008082FE.getD 4 dflt).g.hi = q11EdgeS005G008082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G008082FE.getD 4 dflt).g.hi = N3.frac (6293195272425) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G008082FE.getD 4 dflt).l.lo = q11EdgeS005G008082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G008082FE.getD 4 dflt).l.lo = N3.frac (958043719749) (549755813888) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G008082FE.getD 4 dflt).l.hi = q11EdgeS005G008082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G008082FE.getD 4 dflt).l.hi = N3.frac (1916087439499) (1099511627776) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G008082FE.getD 4 dflt).a.lo = q11EdgeS005G008082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G008082FE.getD 4 dflt).a.lo = N3.frac (1505293356521) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G008082FE.getD 4 dflt).a.hi = q11EdgeS005G008082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G008082FE.getD 4 dflt).a.hi = N3.frac (1505293356523) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-655032809750100000 : Int) * (1916087439499 : Int) * (17612091544786957914930675712 : Int) = (-39221879350684522220599996875 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge671 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.hi) = N3.frac (-39221879350684522220599996875) (17612091544786957914930675712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-655032809750100000 : Int) * (958043719749 : Int) * (8806045772393478957465337856 : Int) = (-19610939675332026222647653125 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge676 : (q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.lo) = N3.frac (-19610939675332026222647653125) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-2880665724521193261 : Int) * (1505293356523 : Int) * (112717385886636530655556324556800 : Int) = (-4336246977485266670899857991503 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.hi) = N3.frac (-4336246977485266670899857991503) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-2880665724521193261 : Int) * (1505293356521 : Int) * (112717385886636530655556324556800 : Int) = (-4336246977479505339450815604981 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.lo) = N3.frac (-4336246977479505339450815604981) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-39221879350684522220599996875 : Int) * 112717385886636530655556324556800 + (-4336246977485266670899857991503 : Int) * 17612091544786957914930675712) * (112717385886636530655556324556800 : Int) = (-255356274821866208882739837991503 : Int) * 17612091544786957914930675712 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.hi)) = N3.frac (-255356274821866208882739837991503) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-19610939675332026222647653125 : Int) * 112717385886636530655556324556800 + (-4336246977479505339450815604981 : Int) * 8806045772393478957465337856) * (112717385886636530655556324556800 : Int) = (-255356274821729440989340775604981 : Int) * 8806045772393478957465337856 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.lo)) = N3.frac (-255356274821729440989340775604981) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G008082E0.g.lo = N3.frac (311299889463) (1099511627776) := by simp only [q11EdgeS005G008082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G008082E0.g.hi = N3.frac (311299889469) (1099511627776) := by simp only [q11EdgeS005G008082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G008082E0.l.lo = N3.frac (253299186373) (549755813888) := by simp only [q11EdgeS005G008082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G008082E0.l.hi = N3.frac (126649593187) (274877906944) := by simp only [q11EdgeS005G008082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G008082E0.a.lo = N3.frac (840047783775) (1099511627776) := by simp only [q11EdgeS005G008082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G008082E0.a.hi = N3.frac (840047783777) (1099511627776) := by simp only [q11EdgeS005G008082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-655032809750100000 : Int) * (126649593187 : Int) * (4403022886196739478732668928 : Int) = (-2592488714968366629142771875 : Int) * 512579326307952809 * 274877906944 := by decide +kernel
  have hBridge707 : (q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) = N3.frac (-2592488714968366629142771875) (4403022886196739478732668928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-655032809750100000 : Int) * (253299186373 : Int) * (8806045772393478957465337856 : Int) = (-5184977429916263482980853125 : Int) * 512579326307952809 * 549755813888 := by decide +kernel
  have hBridge712 : (q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) = N3.frac (-5184977429916263482980853125) (8806045772393478957465337856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-2880665724521193261 : Int) * (840047783777 : Int) * (112717385886636530655556324556800 : Int) = (-2419896857686394403370557526797 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi) = N3.frac (-2419896857686394403370557526797) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (4508695435465461226222252982272 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-2880665724521193261 : Int) * (840047783775 : Int) * (4508695435465461226222252982272 : Int) = (-96795874307225322876860605611 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo) = N3.frac (-96795874307225322876860605611) (4508695435465461226222252982272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-2592488714968366629142771875 : Int) * 112717385886636530655556324556800 + (-2419896857686394403370557526797 : Int) * 4403022886196739478732668928) * (112717385886636530655556324556800 : Int) = (-68787607960876580109425517526797 : Int) * 4403022886196739478732668928 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)) = N3.frac (-68787607960876580109425517526797) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (8806045772393478957465337856 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (4508695435465461226222252982272 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (4508695435465461226222252982272 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-5184977429916263482980853125 : Int) * 4508695435465461226222252982272 + (-96795874307225322876860605611 : Int) * 8806045772393478957465337856) * (4508695435465461226222252982272 : Int) = (-2751504318424352226163057405611 : Int) * 8806045772393478957465337856 * 4508695435465461226222252982272 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)) = N3.frac (-2751504318424352226163057405611) (4508695435465461226222252982272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G008082E2.g.lo = N3.frac (-111112237425) (549755813888) := by simp only [q11EdgeS005G008082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G008082E2.g.hi = N3.frac (-222224474845) (1099511627776) := by simp only [q11EdgeS005G008082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G008082E2.l.lo = N3.frac (414683728099) (1099511627776) := by simp only [q11EdgeS005G008082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G008082E2.l.hi = N3.frac (103670932025) (274877906944) := by simp only [q11EdgeS005G008082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G008082E2.a.lo = N3.frac (-734552842653) (1099511627776) := by simp only [q11EdgeS005G008082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G008082E2.a.hi = N3.frac (-734552842651) (1099511627776) := by simp only [q11EdgeS005G008082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-655032809750100000 : Int) * (103670932025 : Int) * (4403022886196739478732668928 : Int) = (-2122120684179605448029765625 : Int) * 512579326307952809 * 274877906944 := by decide +kernel
  have hBridge743 : (q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.hi) = N3.frac (-2122120684179605448029765625) (4403022886196739478732668928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-655032809750100000 : Int) * (414683728099 : Int) * (17612091544786957914930675712 : Int) = (-8488482736697952016814371875 : Int) * 512579326307952809 * 1099511627776 := by decide +kernel
  have hBridge748 : (q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.lo) = N3.frac (-8488482736697952016814371875) (17612091544786957914930675712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-2880665724521193261 : Int) * (-734552842651 : Int) * (112717385886636530655556324556800 : Int) = (2116001196674344985762094574911 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.hi) = N3.frac (2116001196674344985762094574911) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (102515865261590561800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-2880665724521193261 : Int) * (-734552842653 : Int) * (112717385886636530655556324556800 : Int) = (2116001196680106317211136961433 : Int) * 102515865261590561800 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.lo) = N3.frac (2116001196680106317211136961433) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (4403022886196739478732668928 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-2122120684179605448029765625 : Int) * 112717385886636530655556324556800 + (2116001196674344985762094574911 : Int) * 4403022886196739478732668928) * (112717385886636530655556324556800 : Int) = (-52210288318323554483799905425089 : Int) * 4403022886196739478732668928 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.hi)) = N3.frac (-52210288318323554483799905425089) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (17612091544786957914930675712 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-8488482736697952016814371875 : Int) * 112717385886636530655556324556800 + (2116001196680106317211136961433 : Int) * 17612091544786957914930675712) * (112717385886636530655556324556800 : Int) = (-52210288318186786590400843038567 : Int) * 17612091544786957914930675712 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.lo)) = N3.frac (-52210288318186786590400843038567) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (28179346471659132663889081139200 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-52911198064054607345866972438131 : Int) * 28179346471659132663889081139200 - (-11337501656167837353692267748219 : Int) * 112717385886636530655556324556800) * (22543477177327306131111264911360 : Int) = (-1512238287876651586219580289051 : Int) * 112717385886636530655556324556800 * 28179346471659132663889081139200 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))) = N3.frac (-1512238287876651586219580289051) (22543477177327306131111264911360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-52911198063917839452467910051609 : Int) * 56358692943318265327778162278400 - (-22675003312404058654084066689699 : Int) * 112717385886636530655556324556800) * (112717385886636530655556324556800 : Int) = (-7561191439109722144299776672211 : Int) * 112717385886636530655556324556800 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))) = N3.frac (-7561191439109722144299776672211) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-1512238287876651586219580289051 : Int) * (704483661791478316597227028480000000000000 : Int) = (-3528556005045520367845687341119 : Int) * 93750000000 * 22543477177327306131111264911360 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)))) = N3.frac (-3528556005045520367845687341119) (704483661791478316597227028480000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-7561191439109722144299776672211 : Int) * (3522418308957391582986135142400000000000000 : Int) = (-17642780024589351670032812235159 : Int) * 93750000000 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)))) = N3.frac (-17642780024589351670032812235159) (3522418308957391582986135142400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 704483661791478316597227028480000000000000 + (-3528556005045520367845687341119 : Int) * 1) * (704483661791478316597227028480000000000000 : Int) = (-3528556005045520367845687341119 : Int) * 1 * 704483661791478316597227028480000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) = N3.frac (-3528556005045520367845687341119) (704483661791478316597227028480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 3522418308957391582986135142400000000000000 + (-17642780024589351670032812235159 : Int) * 1) * (3522418308957391582986135142400000000000000 : Int) = (-17642780024589351670032812235159 : Int) * 1 * 3522418308957391582986135142400000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) = N3.frac (-17642780024589351670032812235159) (3522418308957391582986135142400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (2817934647165913266388908113920 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-22675003312404058654084066689699 : Int) * 56358692943318265327778162278400 - (-19148809978065746765453495752839 : Int) * 56358692943318265327778162278400) * (2817934647165913266388908113920 : Int) = (-176309666716915594431528546843 : Int) * 56358692943318265327778162278400 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))) = N3.frac (-176309666716915594431528546843) (2817934647165913266388908113920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (28179346471659132663889081139200 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (563586929433182653277781622784 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (28179346471659132663889081139200 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-11337501656167837353692267748219 : Int) * 563586929433182653277781622784 - (-191488099781341307121530269461 : Int) * 28179346471659132663889081139200) * (28179346471659132663889081139200 : Int) = (-1763096667100771997615754275169 : Int) * 28179346471659132663889081139200 * 563586929433182653277781622784 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))) = N3.frac (-1763096667100771997615754275169) (28179346471659132663889081139200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (2817934647165913266388908113920 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-176309666716915594431528546843 : Int) * (1 : Int) = (0 : Int) * 1 * 2817934647165913266388908113920 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (28179346471659132663889081139200 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-1763096667100771997615754275169 : Int) * (1 : Int) = (0 : Int) * 1 * 28179346471659132663889081139200 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-3528556005045520367845687341119 : Int) * 1 + (0 : Int) * 704483661791478316597227028480000000000000) * (704483661791478316597227028480000000000000 : Int) = (-3528556005045520367845687341119 : Int) * 704483661791478316597227028480000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))))) = N3.frac (-3528556005045520367845687341119) (704483661791478316597227028480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-17642780024589351670032812235159 : Int) * 1 + (0 : Int) * 3522418308957391582986135142400000000000000) * (3522418308957391582986135142400000000000000 : Int) = (-17642780024589351670032812235159 : Int) * 3522418308957391582986135142400000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))))) = N3.frac (-17642780024589351670032812235159) (3522418308957391582986135142400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (563586929433182653277781622784 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (4508695435465461226222252982272 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (4508695435465461226222252982272 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-191488099781341307121530269461 : Int) * 4508695435465461226222252982272 - (-1279862854342818262707384505503 : Int) * 563586929433182653277781622784) * (4508695435465461226222252982272 : Int) = (-252041943907912194264857650185 : Int) * 563586929433182653277781622784 * 4508695435465461226222252982272 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo))) = N3.frac (-252041943907912194264857650185) (4508695435465461226222252982272) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-19148809978065746765453495752839 : Int) * 112717385886636530655556324556800 - (-31996571359820780237658845024097 : Int) * 56358692943318265327778162278400) * (112717385886636530655556324556800 : Int) = (-6301048596310713293248146481581 : Int) * 56358692943318265327778162278400 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi))) = N3.frac (-6301048596310713293248146481581) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (4508695435465461226222252982272 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (4508695435465461226222252982272000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-252041943907912194264857650185 : Int) * (4508695435465461226222252982272000000000 : Int) = (-72388231637863452019158932061125673787 : Int) * 15000000000 * 4508695435465461226222252982272 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)))) = N3.frac (-72388231637863452019158932061125673787) (4508695435465461226222252982272000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (563586929433182653277781622784000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-6301048596310713293248146481581 : Int) * (563586929433182653277781622784000000000000 : Int) = (-9048528952741018889844187512653018475331 : Int) * 15000000000 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)))) = N3.frac (-9048528952741018889844187512653018475331) (563586929433182653277781622784000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (4508695435465461226222252982272000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (2817934647165913266388908113920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-3528556005045520367845687341119 : Int) * 4508695435465461226222252982272000000000 + (-72388231637863452019158932061125673787 : Int) * 704483661791478316597227028480000000000000) * (2817934647165913266388908113920000000000000 : Int) = (-45242644787778881532156414009586295481351 : Int) * 704483661791478316597227028480000000000000 * 4508695435465461226222252982272000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo))))) = N3.frac (-45242644787778881532156414009586295481351) (2817934647165913266388908113920000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (563586929433182653277781622784000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-17642780024589351670032812235159 : Int) * 563586929433182653277781622784000000000000 + (-9048528952741018889844187512653018475331 : Int) * 3522418308957391582986135142400000000000000) * (14089673235829566331944540569600000000000000 : Int) = (-226213223889096592344462094496456710823911 : Int) * 3522418308957391582986135142400000000000000 * 563586929433182653277781622784000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi))))) = N3.frac (-226213223889096592344462094496456710823911) (14089673235829566331944540569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-31996571359820780237658845024097 : Int) * 112717385886636530655556324556800 - (-26714865180120578511242342378979 : Int) * 112717385886636530655556324556800) * (56358692943318265327778162278400 : Int) = (-2640853089850100863208251322559 : Int) * 112717385886636530655556324556800 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo))) = N3.frac (-2640853089850100863208251322559) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (4508695435465461226222252982272 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-1279862854342818262707384505503 : Int) * 112717385886636530655556324556800 - (-26714865201873429126394704765501 : Int) * 4508695435465461226222252982272) * (56358692943318265327778162278400 : Int) = (-2640853078348513720644953936037 : Int) * 4508695435465461226222252982272 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi))) = N3.frac (-2640853078348513720644953936037) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (7044836617914783165972270284800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-2640853089850100863208251322559 : Int) * (7044836617914783165972270284800000000000000 : Int) = (-182165284277271782325223782327293024513237 : Int) * 375000000000 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)))) = N3.frac (-182165284277271782325223782327293024513237) (7044836617914783165972270284800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (7044836617914783165972270284800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-2640853078348513720644953936037 : Int) * (7044836617914783165972270284800000000000000 : Int) = (-182165283483895619327916149071522934707191 : Int) * 375000000000 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)))) = N3.frac (-182165283483895619327916149071522934707191) (7044836617914783165972270284800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (2817934647165913266388908113920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (7044836617914783165972270284800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-45242644787778881532156414009586295481351 : Int) * 7044836617914783165972270284800000000000000 + (-182165284277271782325223782327293024513237 : Int) * 2817934647165913266388908113920000000000000) * (14089673235829566331944540569600000000000000 : Int) = (-590543792493437972311229634702517526433229 : Int) * 2817934647165913266388908113920000000000000 * 7044836617914783165972270284800000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo))))) = N3.frac (-590543792493437972311229634702517526433229) (14089673235829566331944540569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (7044836617914783165972270284800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-226213223889096592344462094496456710823911 : Int) * 7044836617914783165972270284800000000000000 + (-182165283483895619327916149071522934707191 : Int) * 14089673235829566331944540569600000000000000) * (14089673235829566331944540569600000000000000 : Int) = (-590543790856887831000294392639502580238293 : Int) * 14089673235829566331944540569600000000000000 * 7044836617914783165972270284800000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi))))) = N3.frac (-590543790856887831000294392639502580238293) (14089673235829566331944540569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-26714865201873429126394704765501 : Int) * 22543477177327306131111264911360 - (-4543949915748216962385239869503 : Int) * 112717385886636530655556324556800) * (56358692943318265327778162278400 : Int) = (-1997557811566172157234252708993 : Int) * 112717385886636530655556324556800 * 22543477177327306131111264911360 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo))) = N3.frac (-1997557811566172157234252708993) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-26714865180120578511242342378979 : Int) * 112717385886636530655556324556800 - (-22719749710670454027045381734037 : Int) * 112717385886636530655556324556800) * (56358692943318265327778162278400 : Int) = (-1997557734725062242098480322471 : Int) * 112717385886636530655556324556800 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi))) = N3.frac (-1997557734725062242098480322471) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (140896732358295663319445405696000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-1997557811566172157234252708993 : Int) * (140896732358295663319445405696000000000000 : Int) = (-3473808857398322805822080810286948282047 : Int) * 7500000000 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo)))) = N3.frac (-3473808857398322805822080810286948282047) (140896732358295663319445405696000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (140896732358295663319445405696000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-1997557734725062242098480322471 : Int) * (140896732358295663319445405696000000000000 : Int) = (-3473808723769485287356987550875334000409 : Int) * 7500000000 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi)))) = N3.frac (-3473808723769485287356987550875334000409) (140896732358295663319445405696000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (140896732358295663319445405696000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-590543792493437972311229634702517526433229 : Int) * 140896732358295663319445405696000000000000 + (-3473808857398322805822080810286948282047 : Int) * 14089673235829566331944540569600000000000000) * (14089673235829566331944540569600000000000000 : Int) = (-937924678233270252893437715731212354637929 : Int) * 14089673235829566331944540569600000000000000 * 140896732358295663319445405696000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo))))) = N3.frac (-937924678233270252893437715731212354637929) (14089673235829566331944540569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (140896732358295663319445405696000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-590543790856887831000294392639502580238293 : Int) * 140896732358295663319445405696000000000000 + (-3473808723769485287356987550875334000409 : Int) * 14089673235829566331944540569600000000000000) * (14089673235829566331944540569600000000000000 : Int) = (-937924663233836359735993147727035980279193 : Int) * 14089673235829566331944540569600000000000000 * 140896732358295663319445405696000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi))))) = N3.frac (-937924663233836359735993147727035980279193) (14089673235829566331944540569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (3522418308957391582986135142400 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-22719749710670454027045381734037 : Int) * 3522418308957391582986135142400 - (-632507402835634637410316432421 : Int) * 112717385886636530655556324556800) * (22543477177327306131111264911360 : Int) = (-495902563986029125983051179313 : Int) * 112717385886636530655556324556800 * 3522418308957391582986135142400 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo))) = N3.frac (-495902563986029125983051179313) (22543477177327306131111264911360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-4543949915748216962385239869503 : Int) * 56358692943318265327778162278400 - (-10120118446388335719402239111997 : Int) * 22543477177327306131111264911360) * (112717385886636530655556324556800 : Int) = (-2479512685964413373121721123521 : Int) * 22543477177327306131111264911360 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi))) = N3.frac (-2479512685964413373121721123521) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-495902563986029125983051179313 : Int) * (704483661791478316597227028480000000000000 : Int) = (-13292618890464720606599952516384152209401 : Int) * 93750000000 * 22543477177327306131111264911360 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo)))) = N3.frac (-13292618890464720606599952516384152209401) (704483661791478316597227028480000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-2479512685964413373121721123521 : Int) * (3522418308957391582986135142400000000000000 : Int) = (-66463090861385478095696047293653066270217 : Int) * 93750000000 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi)))) = N3.frac (-66463090861385478095696047293653066270217) (3522418308957391582986135142400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (343650566727550398340110745600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-937924678233270252893437715731212354637929 : Int) * 704483661791478316597227028480000000000000 + (-13292618890464720606599952516384152209401 : Int) * 14089673235829566331944540569600000000000000) * (343650566727550398340110745600000000000000 : Int) = (-29360416001038162561596018684363302410389 : Int) * 14089673235829566331944540569600000000000000 * 704483661791478316597227028480000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo))))) = N3.frac (-29360416001038162561596018684363302410389) (343650566727550398340110745600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-937924663233836359735993147727035980279193 : Int) * 3522418308957391582986135142400000000000000 + (-66463090861385478095696047293653066270217 : Int) * 14089673235829566331944540569600000000000000) * (14089673235829566331944540569600000000000000 : Int) = (-1203777026679378272118777336901648245360061 : Int) * 14089673235829566331944540569600000000000000 * 3522418308957391582986135142400000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi))))) = N3.frac (-1203777026679378272118777336901648245360061) (14089673235829566331944540569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-10120118446388335719402239111997 : Int) * 22543477177327306131111264911360 - (-3885288258499641626069663267253 : Int) * 56358692943318265327778162278400) * (112717385886636530655556324556800 : Int) = (-813795600278463308456161887729 : Int) * 56358692943318265327778162278400 * 22543477177327306131111264911360 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo))) = N3.frac (-813795600278463308456161887729) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (3522418308957391582986135142400 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-632507402835634637410316432421 : Int) * 112717385886636530655556324556800 - (-19426441294010544924222588722787 : Int) * 3522418308957391582986135142400) * (22543477177327306131111264911360 : Int) = (-162759119345952694581507422937 : Int) * 3522418308957391582986135142400 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi))) = N3.frac (-162759119345952694581507422937) (22543477177327306131111264911360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (-813795600278463308456161887729 : Int) * (3522418308957391582986135142400000000000000 : Int) = (-25431112508430713189162237888712529370757 : Int) * 93750000000 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo)))) = N3.frac (-25431112508430713189162237888712529370757) (3522418308957391582986135142400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (-162759119345952694581507422937 : Int) * (704483661791478316597227028480000000000000 : Int) = (-5086222479506768665890122735254080859021 : Int) * 93750000000 * 22543477177327306131111264911360 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi)))) = N3.frac (-5086222479506768665890122735254080859021) (704483661791478316597227028480000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (343650566727550398340110745600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-29360416001038162561596018684363302410389 : Int) * 3522418308957391582986135142400000000000000 + (-25431112508430713189162237888712529370757 : Int) * 343650566727550398340110745600000000000000) * (14089673235829566331944540569600000000000000 : Int) = (-1305501506076287517782085717613745516308977 : Int) * 343650566727550398340110745600000000000000 * 3522418308957391582986135142400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo))))) = N3.frac (-1305501506076287517782085717613745516308977) (14089673235829566331944540569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-1203777026679378272118777336901648245360061 : Int) * 704483661791478316597227028480000000000000 + (-5086222479506768665890122735254080859021 : Int) * 14089673235829566331944540569600000000000000) * (14089673235829566331944540569600000000000000 : Int) = (-1305501476269513645436579791606729862540481 : Int) * 14089673235829566331944540569600000000000000 * 704483661791478316597227028480000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi))))) = N3.frac (-1305501476269513645436579791606729862540481) (14089673235829566331944540569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (2254347717732730613111126491136 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-19426441294010544924222588722787 : Int) * 2254347717732730613111126491136 - (-406380213637654571804488746627 : Int) * 112717385886636530655556324556800) * (112717385886636530655556324556800 : Int) = (892569387872183666001848608563 : Int) * 112717385886636530655556324556800 * 2254347717732730613111126491136 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))) = N3.frac (892569387872183666001848608563) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (22543477177327306131111264911360 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (7044836617914783165972270284800 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-3885288258499641626069663267253 : Int) * 7044836617914783165972270284800 - (-1269938182847543446794417482367 : Int) * 22543477177327306131111264911360) * (112717385886636530655556324556800 : Int) = (892569633062487018362363381607 : Int) * 22543477177327306131111264911360 * 7044836617914783165972270284800 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))) = N3.frac (892569633062487018362363381607) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (892569387872183666001848608563 : Int) * (3522418308957391582986135142400000000000000 : Int) = (27892793370708216433267041128926467130479 : Int) * 93750000000 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo)))) = N3.frac (27892793370708216433267041128926467130479) (3522418308957391582986135142400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (892569633062487018362363381607 : Int) * (3522418308957391582986135142400000000000000 : Int) = (27892801032905196112803026669097962206131 : Int) * 93750000000 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi)))) = N3.frac (27892801032905196112803026669097962206131) (3522418308957391582986135142400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-1305501506076287517782085717613745516308977 : Int) * 3522418308957391582986135142400000000000000 + (27892793370708216433267041128926467130479 : Int) * 14089673235829566331944540569600000000000000) * (14089673235829566331944540569600000000000000 : Int) = (-1193930332593454652049017553098039647787061 : Int) * 14089673235829566331944540569600000000000000 * 3522418308957391582986135142400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))))) = N3.frac (-1193930332593454652049017553098039647787061) (14089673235829566331944540569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-1305501476269513645436579791606729862540481 : Int) * 3522418308957391582986135142400000000000000 + (27892801032905196112803026669097962206131 : Int) * 14089673235829566331944540569600000000000000) * (14089673235829566331944540569600000000000000 : Int) = (-1193930272137892860985367684930338013715957 : Int) * 14089673235829566331944540569600000000000000 * 3522418308957391582986135142400000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))))) = N3.frac (-1193930272137892860985367684930338013715957) (14089673235829566331944540569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (2254347717732730613111126491136 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-19237829744283644670350908227723 : Int) * 2254347717732730613111126491136 - (-2005567523704299026745941688735 : Int) * 14089673235829566331944540569600) * (56358692943318265327778162278400 : Int) = (-26812130884527103012755090692517 : Int) * 14089673235829566331944540569600 * 2254347717732730613111126491136 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo))) = N3.frac (-26812130884527103012755090692517) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (11271738588663653065555632455680 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-76951318977066194734704101717631 : Int) * 14089673235829566331944540569600 - (-12534797023168964903837018352909 : Int) * 56358692943318265327778162278400) * (11271738588663653065555632455680 : Int) = (-5362426176878067023871205661199 : Int) * 56358692943318265327778162278400 * 14089673235829566331944540569600 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi))) = N3.frac (-5362426176878067023871205661199) (11271738588663653065555632455680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-26812130884527103012755090692517 : Int) * (3522418308957391582986135142400000000000000 : Int) = (-1304044993379061478981147598885478881053649 : Int) * 187500000000 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo)))) = N3.frac (-1304044993379061478981147598885478881053649) (3522418308957391582986135142400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (11271738588663653065555632455680 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-5362426176878067023871205661199 : Int) * (704483661791478316597227028480000000000000 : Int) = (-260808998674481916741986034890267045622803 : Int) * 187500000000 * 11271738588663653065555632455680 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi)))) = N3.frac (-260808998674481916741986034890267045622803) (704483661791478316597227028480000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 3522418308957391582986135142400000000000000 + (-1304044993379061478981147598885478881053649 : Int) * 1) * (3522418308957391582986135142400000000000000 : Int) = (-1304044993379061478981147598885478881053649 : Int) * 1 * 3522418308957391582986135142400000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo))))) = N3.frac (-1304044993379061478981147598885478881053649) (3522418308957391582986135142400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 704483661791478316597227028480000000000000 + (-260808998674481916741986034890267045622803 : Int) * 1) * (704483661791478316597227028480000000000000 : Int) = (-260808998674481916741986034890267045622803 : Int) * 1 * 704483661791478316597227028480000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi))))) = N3.frac (-260808998674481916741986034890267045622803) (704483661791478316597227028480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (1761209154478695791493067571200 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-3051977381727070062265050954057 : Int) * 56358692943318265327778162278400 - (-76951318977066194734704101717631 : Int) * 1761209154478695791493067571200) * (56358692943318265327778162278400 : Int) = (-20711957238200047257777528812193 : Int) * 1761209154478695791493067571200 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo))) = N3.frac (-20711957238200047257777528812193) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-97663276215197858045782099336563 : Int) * 14089673235829566331944540569600 - (-19237829744283644670350908227723 : Int) * 56358692943318265327778162278400) * (56358692943318265327778162278400 : Int) = (-20711957238063279364378466425671 : Int) * 56358692943318265327778162278400 * 14089673235829566331944540569600 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi))) = N3.frac (-20711957238063279364378466425671) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (5635869294331826532777816227840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-20711957238200047257777528812193 : Int) * (5635869294331826532777816227840000000000000 : Int) = (-450194188310627718791033090380964454071711 : Int) * 300000000000 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo)))) = N3.frac (-450194188310627718791033090380964454071711) (5635869294331826532777816227840000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (5635869294331826532777816227840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-20711957238063279364378466425671 : Int) * (5635869294331826532777816227840000000000000 : Int) = (-450194188307654937897000295684336315690617 : Int) * 300000000000 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi)))) = N3.frac (-450194188307654937897000295684336315690617) (5635869294331826532777816227840000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (3522418308957391582986135142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (5635869294331826532777816227840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (28179346471659132663889081139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-1304044993379061478981147598885478881053649 : Int) * 5635869294331826532777816227840000000000000 + (-450194188310627718791033090380964454071711 : Int) * 3522418308957391582986135142400000000000000) * (28179346471659132663889081139200000000000000 : Int) = (-12683330888585630425804346242988653318787747 : Int) * 3522418308957391582986135142400000000000000 * 5635869294331826532777816227840000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo))))) = N3.frac (-12683330888585630425804346242988653318787747) (28179346471659132663889081139200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (704483661791478316597227028480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (5635869294331826532777816227840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (5635869294331826532777816227840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-260808998674481916741986034890267045622803 : Int) * 5635869294331826532777816227840000000000000 + (-450194188307654937897000295684336315690617 : Int) * 704483661791478316597227028480000000000000) * (5635869294331826532777816227840000000000000 : Int) = (-2536666177703510271832888574806472680673041 : Int) * 704483661791478316597227028480000000000000 * 5635869294331826532777816227840000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi))))) = N3.frac (-2536666177703510271832888574806472680673041) (5635869294331826532777816227840000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-28531352656594801043192290497561 : Int) * 56358692943318265327778162278400 - (-97663276215197858045782099336563 : Int) * 14089673235829566331944540569600) * (56358692943318265327778162278400 : Int) = (-16462134411181346126987062653681 : Int) * 14089673235829566331944540569600 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo))) = N3.frac (-16462134411181346126987062653681) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (1761209154478695791493067571200 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-114125410603843194851641200796983 : Int) * 1761209154478695791493067571200 - (-3051977381727070062265050954057 : Int) * 56358692943318265327778162278400) * (56358692943318265327778162278400 : Int) = (-16462134388576952859159570267159 : Int) * 56358692943318265327778162278400 * 1761209154478695791493067571200 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi))) = N3.frac (-16462134388576952859159570267159) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (28179346471659132663889081139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-16462134411181346126987062653681 : Int) * (28179346471659132663889081139200000000000000 : Int) = (-36697037558645578982477635147587207236109 : Int) * 500000000000 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo)))) = N3.frac (-36697037558645578982477635147587207236109) (28179346471659132663889081139200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (28179346471659132663889081139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-16462134388576952859159570267159 : Int) * (28179346471659132663889081139200000000000000 : Int) = (-36697037508256349492500846573991852658651 : Int) * 500000000000 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi)))) = N3.frac (-36697037508256349492500846573991852658651) (28179346471659132663889081139200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (28179346471659132663889081139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (28179346471659132663889081139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (42956320840943799792513843200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-12683330888585630425804346242988653318787747 : Int) * 28179346471659132663889081139200000000000000 + (-36697037558645578982477635147587207236109 : Int) * 28179346471659132663889081139200000000000000) * (42956320840943799792513843200000000000000 : Int) = (-19390286472780908543882353472768659338451 : Int) * 28179346471659132663889081139200000000000000 * 28179346471659132663889081139200000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo))))) = N3.frac (-19390286472780908543882353472768659338451) (42956320840943799792513843200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (5635869294331826532777816227840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (28179346471659132663889081139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (1761209154478695791493067571200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-2536666177703510271832888574806472680673041 : Int) * 28179346471659132663889081139200000000000000 + (-36697037508256349492500846573991852658651 : Int) * 5635869294331826532777816227840000000000000) * (1761209154478695791493067571200000000000000 : Int) = (-795001745376612981791058982537897203501491 : Int) * 5635869294331826532777816227840000000000000 * 28179346471659132663889081139200000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi))))) = N3.frac (-795001745376612981791058982537897203501491) (1761209154478695791493067571200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-255356274821866208882739837991503 : Int) * 56358692943318265327778162278400 - (-114125410603843194851641200796983 : Int) * 112717385886636530655556324556800) * (112717385886636530655556324556800 : Int) = (-27105453614179819179457436397537 : Int) * 112717385886636530655556324556800 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo))) = N3.frac (-27105453614179819179457436397537) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-255356274821729440989340775604981 : Int) * 14089673235829566331944540569600 - (-28531352656594801043192290497561 : Int) * 112717385886636530655556324556800) * (112717385886636530655556324556800 : Int) = (-27105453568971032643802451624493 : Int) * 112717385886636530655556324556800 * 14089673235829566331944540569600 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi))) = N3.frac (-27105453568971032643802451624493) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-27105453614179819179457436397537 : Int) * (1 : Int) = (0 : Int) * 1 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-27105453568971032643802451624493 : Int) * (1 : Int) = (0 : Int) * 1 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (42956320840943799792513843200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (42956320840943799792513843200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-19390286472780908543882353472768659338451 : Int) * 1 + (0 : Int) * 42956320840943799792513843200000000000000) * (42956320840943799792513843200000000000000 : Int) = (-19390286472780908543882353472768659338451 : Int) * 42956320840943799792513843200000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo))))) = N3.frac (-19390286472780908543882353472768659338451) (42956320840943799792513843200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (1761209154478695791493067571200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (1761209154478695791493067571200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-795001745376612981791058982537897203501491 : Int) * 1 + (0 : Int) * 1761209154478695791493067571200000000000000) * (1761209154478695791493067571200000000000000 : Int) = (-795001745376612981791058982537897203501491 : Int) * 1761209154478695791493067571200000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi))))) = N3.frac (-795001745376612981791058982537897203501491) (1761209154478695791493067571200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (2254347717732730613111126491136 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-52911198064054607345866972438131 : Int) * 2254347717732730613111126491136 - (-406380213637654571804488746627 : Int) * 112717385886636530655556324556800) * (112717385886636530655556324556800 : Int) = (-32592187382171878755642535106781 : Int) * 112717385886636530655556324556800 * 2254347717732730613111126491136 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))) = N3.frac (-32592187382171878755642535106781) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (7044836617914783165972270284800 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-52911198063917839452467910051609 : Int) * 7044836617914783165972270284800 - (-1269938182847543446794417482367 : Int) * 112717385886636530655556324556800) * (112717385886636530655556324556800 : Int) = (-32592187138357144303757230333737 : Int) * 112717385886636530655556324556800 * 7044836617914783165972270284800 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))) = N3.frac (-32592187138357144303757230333737) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (11271738588663653065555632455680 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-68787607960876580109425517526797 : Int) * 112717385886636530655556324556800 - (-52210288318186786590400843038567 : Int) * 112717385886636530655556324556800) * (11271738588663653065555632455680 : Int) = (-1657731964268979351902467448823 : Int) * 112717385886636530655556324556800 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.lo))) = N3.frac (-1657731964268979351902467448823) (11271738588663653065555632455680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (4508695435465461226222252982272 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-2751504318424352226163057405611 : Int) * 112717385886636530655556324556800 - (-52210288318323554483799905425089 : Int) * 4508695435465461226222252982272) * (56358692943318265327778162278400 : Int) = (-8288659821142625585138264857593 : Int) * 4508695435465461226222252982272 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.hi))) = N3.frac (-8288659821142625585138264857593) (56358692943318265327778162278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (11271738588663653065555632455680 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-32592187382171878755642535106781 : Int) * 11271738588663653065555632455680 + (-1657731964268979351902467448823 : Int) * 112717385886636530655556324556800) * (112717385886636530655556324556800 : Int) = (-49169507024861672274667209595011 : Int) * 112717385886636530655556324556800 * 11271738588663653065555632455680 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.lo)))) = N3.frac (-49169507024861672274667209595011) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (56358692943318265327778162278400 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-32592187138357144303757230333737 : Int) * 56358692943318265327778162278400 + (-8288659821142625585138264857593 : Int) * 112717385886636530655556324556800) * (112717385886636530655556324556800 : Int) = (-49169506780642395474033760048923 : Int) * 112717385886636530655556324556800 * 56358692943318265327778162278400 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.hi)))) = N3.frac (-49169506780642395474033760048923) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (8193267982662925680640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-655032809750100000 : Int) * (157148464642155793327314923 : Int) * (8193267982662925680640000000000000000 : Int) = (-25106683010357451816316002686616495303 : Int) * 512579326307952809 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G008082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-25106683010357451816316002686616495303) (8193267982662925680640000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (512579326307952809 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (2687391898313439623249920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-655032809750100000 : Int) * (1257187716482548928405104471 : Int) * (2687391898313439623249920000000000000000 : Int) = (-8234992023108761301866954227742579026971 : Int) * 512579326307952809 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G008082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-8234992023108761301866954227742579026971) (2687391898313439623249920000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (14089673235829566331944540569600 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (4508695435465461226222252982272 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-12534797023168964903837018352909 : Int) * 4508695435465461226222252982272 - (-2751504318424352226163057405611 : Int) * 14089673235829566331944540569600) * (112717385886636530655556324556800 : Int) = (-31490768224742913576619711682997 : Int) * 14089673235829566331944540569600 * 4508695435465461226222252982272 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo))) = N3.frac (-31490768224742913576619711682997) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (2254347717732730613111126491136 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-2005567523704299026745941688735 : Int) * 112717385886636530655556324556800 - (-68787607960876580109425517526797 : Int) * 2254347717732730613111126491136) * (112717385886636530655556324556800 : Int) = (-31490768224338371227871566909953 : Int) * 2254347717732730613111126491136 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi))) = N3.frac (-31490768224338371227871566909953) (112717385886636530655556324556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (8193267982662925680640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (687972325968240543551979520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-25106683010357451816316002686616495303 : Int) * 112717385886636530655556324556800 + (-31490768224742913576619711682997 : Int) * 8193267982662925680640000000000000000) * (687972325968240543551979520000000000000000 : Int) = (-2300362354916666398735345158529981113930429 : Int) * 8193267982662925680640000000000000000 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)))) = N3.frac (-2300362354916666398735345158529981113930429) (687972325968240543551979520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (2687391898313439623249920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (687972325968240543551979520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-8234992023108761301866954227742579026971 : Int) * 112717385886636530655556324556800 + (-31490768224338371227871566909953 : Int) * 2687391898313439623249920000000000000000) * (687972325968240543551979520000000000000000 : Int) = (-2300362353816345647354304826430231334420201 : Int) * 2687391898313439623249920000000000000000 * 112717385886636530655556324556800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)))) = N3.frac (-2300362353816345647354304826430231334420201) (687972325968240543551979520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (687972325968240543551979520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (687972325968240543551979520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-2300362354916666398735345158529981113930429 : Int) * 1 + (0 : Int) * 687972325968240543551979520000000000000000) * (687972325968240543551979520000000000000000 : Int) = (-2300362354916666398735345158529981113930429 : Int) * 687972325968240543551979520000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)))) + (0 : Rat)) = N3.frac (-2300362354916666398735345158529981113930429) (687972325968240543551979520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (687972325968240543551979520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (687972325968240543551979520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-2300362353816345647354304826430231334420201 : Int) * 1 + (0 : Int) * 687972325968240543551979520000000000000000) * (687972325968240543551979520000000000000000 : Int) = (-2300362353816345647354304826430231334420201 : Int) * 687972325968240543551979520000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)))) + (0 : Rat)) = N3.frac (-2300362353816345647354304826430231334420201) (687972325968240543551979520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (687972325968240543551979520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (343986162984120271775989760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-49169507024861672274667209595011 : Int) * 687972325968240543551979520000000000000000 - (-2300362353816345647354304826430231334420201 : Int) * 112717385886636530655556324556800) * (343986162984120271775989760000000000000000 : Int) = (1000127749708277583581122110495965886936663 : Int) * 112717385886636530655556324556800 * 687972325968240543551979520000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.lo)))) - (((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)))) + (0 : Rat))) = N3.frac (1000127749708277583581122110495965886936663) (343986162984120271775989760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (112717385886636530655556324556800 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (687972325968240543551979520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (343986162984120271775989760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-49169506780642395474033760048923 : Int) * 687972325968240543551979520000000000000000 - (-2300362354916666398735345158529981113930429 : Int) * 112717385886636530655556324556800) * (343986162984120271775989760000000000000000 : Int) = (1000127751003736045211075411146939409504277 : Int) * 112717385886636530655556324556800 * 687972325968240543551979520000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.hi)))) - (((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)))) + (0 : Rat))) = N3.frac (1000127751003736045211075411146939409504277) (343986162984120271775989760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (7044836617914783165972270284800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-1193930332593454652049017553098039647787061 : Int) * (7044836617914783165972270284800000000000000 : Int) = (-1193930332593454652049017553098039647787061 : Int) * 1 * 14089673235829566331944540569600000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo)))))) = N3.frac (-1193930332593454652049017553098039647787061) (7044836617914783165972270284800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (14089673235829566331944540569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (7044836617914783165972270284800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-1193930272137892860985367684930338013715957 : Int) * (7044836617914783165972270284800000000000000 : Int) = (-1193930272137892860985367684930338013715957 : Int) * 1 * 14089673235829566331944540569600000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi)))))) = N3.frac (-1193930272137892860985367684930338013715957) (7044836617914783165972270284800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (343986162984120271775989760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (7044836617914783165972270284800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((1000127749708277583581122110495965886936663 : Int) * 7044836617914783165972270284800000000000000 - (-1193930272137892860985367684930338013715957 : Int) * 343986162984120271775989760000000000000000) * (176120915447869579149306757120000000000000000 : Int) = (541913664654085444318168712697192984454470381 : Int) * 343986162984120271775989760000000000000000 * 7044836617914783165972270284800000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.lo)))) - (((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))))))) = N3.frac (541913664654085444318168712697192984454470381) (176120915447869579149306757120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (343986162984120271775989760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (7044836617914783165972270284800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((1000127751003736045211075411146939409504277 : Int) * 7044836617914783165972270284800000000000000 - (-1193930332593454652049017553098039647787061 : Int) * 343986162984120271775989760000000000000000) * (176120915447869579149306757120000000000000000 : Int) = (541913666828749221449296049334683968860866349 : Int) * 343986162984120271775989760000000000000000 * 7044836617914783165972270284800000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.hi)))) - (((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))))))) = N3.frac (541913666828749221449296049334683968860866349) (176120915447869579149306757120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (1761209154478695791493067571200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((541913664654085444318168712697192984454470381 : Int) * 1761209154478695791493067571200000000000000 - (-795001745376612981791058982537897203501491 : Int) * 176120915447869579149306757120000000000000000) * (176120915447869579149306757120000000000000000 : Int) = (621413839191746742497274610950982704804619481 : Int) * 176120915447869579149306757120000000000000000 * 1761209154478695791493067571200000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.lo)))) - (((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi)))))) = N3.frac (621413839191746742497274610950982704804619481) (176120915447869579149306757120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (42956320840943799792513843200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((541913666828749221449296049334683968860866349 : Int) * 42956320840943799792513843200000000000000 - (-19390286472780908543882353472768659338451 : Int) * 176120915447869579149306757120000000000000000) * (176120915447869579149306757120000000000000000 : Int) = (621413841367150946479213698573035472148515449 : Int) * 176120915447869579149306757120000000000000000 * 42956320840943799792513843200000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.hi)))) - (((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo)))))) = N3.frac (621413841367150946479213698573035472148515449) (176120915447869579149306757120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (72350479649 : Int) * (137438953472 : Int) = (72350479649 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G008082FS48.d.lo) = N3.frac (72350479649) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (289401919509 : Int) * (549755813888 : Int) = (289401919509 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G008082FS48.d.hi) = N3.frac (289401919509) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((621413839191746742497274610950982704804619481 : Int) * 549755813888 - (289401919509 : Int) * 176120915447869579149306757120000000000000000) * (176120915447869579149306757120000000000000000 : Int) = (528700438607901989386781829212857704804619481 : Int) * 176120915447869579149306757120000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.lo)))) - (((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G008082FS48.d.hi)) = N3.frac (528700438607901989386781829212857704804619481) (176120915447869579149306757120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((621413841367150946479213698573035472148515449 : Int) * 137438953472 - (72350479649 : Int) * 176120915447869579149306757120000000000000000) * (176120915447869579149306757120000000000000000 : Int) = (528700441075796771443196488470535472148515449 : Int) * 176120915447869579149306757120000000000000000 * 137438953472 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.hi)))) - (((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G008082FS48.d.lo)) = N3.frac (528700441075796771443196488470535472148515449) (176120915447869579149306757120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G008082D.lo = N3.frac (528700438607901989386781829212857704804619481) (176120915447869579149306757120000000000000000) := by simp only [q11EdgeS005G008082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G008082D.hi = N3.frac (528700441075796771443196488470535472148515449) (176120915447869579149306757120000000000000000) := by simp only [q11EdgeS005G008082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (528700438607901989386781829212857704804619481 : Int) * 176120915447869579149306757120000000000000000 = (528700438607901989386781829212857704804619481 : Int) * 176120915447869579149306757120000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.lo)))) - (((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G008082FS48.d.hi)) = q11EdgeS005G008082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (176120915447869579149306757120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (528700441075796771443196488470535472148515449 : Int) * 176120915447869579149306757120000000000000000 = (528700441075796771443196488470535472148515449 : Int) * 176120915447869579149306757120000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E2.l.hi) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E2.a.hi)))) - (((q11EdgeS005G008082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * q11EdgeS005G008082E0.l.lo) + (q11EdgeS005G008082Yp * q11EdgeS005G008082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 0 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 5 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 6 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 7 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082PE.getD 8 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 0 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 1 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 2 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 4 dflt).l.hi) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G008082Xp * (q11EdgeS005G008082FE.getD 3 dflt).l.lo) + (q11EdgeS005G008082Yp * (q11EdgeS005G008082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G008082FS48.d.lo)) = q11EdgeS005G008082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G008082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G008082C q11LiteralS005G008082S = q11EdgeS005G008082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G008082C q11LiteralS005G008082S q11EdgeS005G008082X q11EdgeS005G008082Y q11EdgeS005G008082PE q11EdgeS005G008082FE q11EdgeS005G008082E0 q11EdgeS005G008082E2 q11LiteralS005G008082FS48 q11EdgeS005G008082W
    q11EdgeS005G008082X_exact q11EdgeS005G008082Y_exact q11EdgeS005G008082PE_exact q11EdgeS005G008082FE_exact q11EdgeS005G008082E0_exact q11EdgeS005G008082E2_exact q11LiteralS005G008082FS48_exact q11EdgeS005G008082WCore_exact
theorem q11EdgeS005G008082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G008082C q11LiteralS005G008082S = (q11EdgeS005G008082W, q11EdgeS005G008082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G008082C q11LiteralS005G008082S q11EdgeS005G008082X q11EdgeS005G008082Y q11EdgeS005G008082Xp q11EdgeS005G008082Yp q11EdgeS005G008082PE q11EdgeS005G008082FE q11EdgeS005G008082E0 q11EdgeS005G008082E2 q11LiteralS005G008082FS48 q11EdgeS005G008082W q11EdgeS005G008082D
    q11EdgeS005G008082X_exact q11EdgeS005G008082Y_exact q11EdgeS005G008082Xp_exact q11EdgeS005G008082Yp_exact q11EdgeS005G008082PE_exact q11EdgeS005G008082FE_exact q11EdgeS005G008082E0_exact q11EdgeS005G008082E2_exact q11LiteralS005G008082FS48_exact q11EdgeS005G008082WCore_exact q11EdgeS005G008082DCore_exact
def q11EdgeS005G008082TAtanMagnitude : Rat := ((512424947 : Rat) / 500000000)
def q11EdgeS005G008082TAtanReduced : Rat := ((500000000 : Rat) / 512424947)
def q11EdgeS005G008082TAtanRatio : Rat := ((462725159 : Rat) / 3549699788)
def q11EdgeS005G008082TAtanDown : Rat := ((71664045295 : Rat) / 549755813888)
def q11EdgeS005G008082TAtanUp : Rat := ((143328090591 : Rat) / 1099511627776)
def q11EdgeS005G008082TAtanIndex : Nat := 3
theorem q11EdgeS005G008082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G008082T = q11EdgeS005G008082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G008082T = N3.frac (512424947) (500000000) := by simp only [q11LiteralS005G008082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 500000000 ≤ (512424947 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G008082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G008082TAtanMagnitude = N3.frac (512424947) (500000000) := by simp only [q11EdgeS005G008082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (512424947 : Int) * 500000000 = (512424947 : Int) * 500000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G008082T = q11EdgeS005G008082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G008082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G008082TAtanMagnitude = q11EdgeS005G008082TAtanReduced := by
  have hBridge1 : q11EdgeS005G008082TAtanMagnitude = N3.frac (512424947) (500000000) := by simp only [q11EdgeS005G008082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G008082TAtanReduced = N3.frac (500000000) (512424947) := by simp only [q11EdgeS005G008082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (500000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 500000000 < (512424947 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G008082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (512424947 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (512424947 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 500000000 * (512424947 : Int) = (500000000 : Int) * 1 * (512424947 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G008082TAtanMagnitude) = N3.frac (500000000) (512424947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G008082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G008082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G008082TAtanMagnitude) = N3.frac (500000000) (512424947) := hBridge14.trans hBridge13
  have hInt16 : (512424947 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (512424947 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (500000000 : Int) * 512424947 = (500000000 : Int) * 512424947 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G008082TAtanMagnitude) = q11EdgeS005G008082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G008082TAtanIndex_exact : atIdx q11EdgeS005G008082TAtanReduced = q11EdgeS005G008082TAtanIndex := by
  have hBridge1 : q11EdgeS005G008082TAtanReduced = N3.frac (500000000) (512424947) := by simp only [q11EdgeS005G008082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (512424947 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 512424947 ≤ (500000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (512424947 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 512424947 ≤ (500000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (512424947 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 512424947 ≤ (500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G008082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G008082TAtanIndex]
theorem q11EdgeS005G008082TAtanRatio_exact : (q11EdgeS005G008082TAtanReduced - (q11EdgeS005G008082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G008082TAtanReduced * ((q11EdgeS005G008082TAtanIndex : Rat) / 4)) = q11EdgeS005G008082TAtanRatio := by
  have hBridge1 : q11EdgeS005G008082TAtanReduced = N3.frac (500000000) (512424947) := by simp only [q11EdgeS005G008082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G008082TAtanRatio = N3.frac (462725159) (3549699788) := by simp only [q11EdgeS005G008082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G008082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G008082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G008082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G008082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (512424947 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2049699788 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((500000000 : Int) * 4 - (3 : Int) * 512424947) * (2049699788 : Int) = (462725159 : Int) * 512424947 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G008082TAtanReduced - ((q11EdgeS005G008082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (462725159) (2049699788) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (512424947 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (512424947 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (500000000 : Int) * (3 : Int) * (512424947 : Int) = (375000000 : Int) * 512424947 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G008082TAtanReduced * ((q11EdgeS005G008082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (375000000) (512424947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (512424947 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (512424947 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 512424947 + (375000000 : Int) * 1) * (512424947 : Int) = (887424947 : Int) * 1 * 512424947 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G008082TAtanReduced * ((q11EdgeS005G008082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (887424947) (512424947) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2049699788 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (512424947 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3549699788 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (887424947 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (462725159 : Int) * 512424947 * (3549699788 : Int) = (462725159 : Int) * 2049699788 * (887424947 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G008082TAtanReduced - ((q11EdgeS005G008082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082TAtanReduced * ((q11EdgeS005G008082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (462725159) (3549699788) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (3549699788 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3549699788 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (462725159 : Int) * 3549699788 = (462725159 : Int) * 3549699788 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G008082TAtanReduced - ((q11EdgeS005G008082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G008082TAtanReduced * ((q11EdgeS005G008082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G008082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G008082TAtanDown_exact : rdn q11EdgeS005G008082TAtanRatio = q11EdgeS005G008082TAtanDown := by
  have hBridge1 : q11EdgeS005G008082TAtanRatio = N3.frac (462725159) (3549699788) := by simp only [q11EdgeS005G008082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (3549699788 : Nat) := by decide +kernel
  have hInt3 : (143328090590 : Int) * 3549699788 ≤ (462725159 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (462725159 : Int) * 1099511627776 < ((143328090590 : Int)+1) * 3549699788 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G008082TAtanRatio * (1099511627776 : Rat)⌋ = (143328090590 : Int) := N3.floor_mul (143328090590 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G008082TAtanRatio) = N3.frac (143328090590) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (143328090590 : Int) * 549755813888 = (71664045295 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G008082TAtanRatio) = q11EdgeS005G008082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G008082TAtanUp_exact : rup q11EdgeS005G008082TAtanRatio = q11EdgeS005G008082TAtanUp := by
  have hBridge1 : q11EdgeS005G008082TAtanRatio = N3.frac (462725159) (3549699788) := by simp only [q11EdgeS005G008082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G008082TAtanRatio) = N3.frac (-462725159) (3549699788) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (462725159) (3549699788))
  have hInt3 : 0 < (3549699788 : Nat) := by decide +kernel
  have hInt4 : (-143328090591 : Int) * 3549699788 ≤ (-462725159 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-462725159 : Int) * 1099511627776 < ((-143328090591 : Int)+1) * 3549699788 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G008082TAtanRatio) * (1099511627776 : Rat)⌋ = (-143328090591 : Int) := N3.floor_mul (-143328090591 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G008082TAtanRatio) = N3.frac (143328090591) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G008082TAtanUp = N3.frac (143328090591) (1099511627776) := by simp only [q11EdgeS005G008082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (143328090591 : Int) * 1099511627776 = (143328090591 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G008082TAtanRatio) = q11EdgeS005G008082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G008082TAtanH0 : Rat := ((1737758903800944115279931511182839233728784683779671658247732035509028308691803137784137483733883336767451840552568431457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS005G008082TAtanH1 : Rat := ((1907978951632901975709850300083864138922328519566232982357001479182972099782138305547703206112191 : Rat) / (693 * 2 ^ 312))
def q11EdgeS005G008082TAtanH2 : Rat := ((18902453927588433963540402689539706039265228014084375380019054611954953637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G008082TAtanH3 : Rat := ((8925185135066141782737360286929414391014884195839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G008082TAtanH4 : Rat := ((3278324385447835925708759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G008082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G008082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G008082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G008082TAtanP1 : Rat := ((5135735388043811637025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G008082TAtanP2 : Rat := ((26375777976005520493352926540938810350850625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G008082TAtanP3 : Rat := ((135459016338558132492008586632914856404317350676244280482494390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G008082TAtanP4 : Rat := ((695681663839537871189989578983126332537335586456909430617281409151039273608661062890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G008082TAtanP5 : Rat := ((3572836939793913551177701053191179989134591502079328493906568439109003189239820930041938706321114759775390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G008082TAtanP6 : Rat := ((18349145107409759086951831094167239599492349267768291096193454971106805369101373631335999358443283700016231317284586984590087890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G008082TAtanH6_exact : hsum (-q11EdgeS005G008082TAtanDown ^ 2) 6 0 = q11EdgeS005G008082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G008082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G008082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G008082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G008082TAtanH5_exact : hsum (-q11EdgeS005G008082TAtanDown ^ 2) 5 1 = q11EdgeS005G008082TAtanH5 := by
  have hBridge1 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71664045295 : Int) * (71664045295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082TAtanDown ^ 2) = (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) := pow_two q11EdgeS005G008082TAtanDown
  have hBridge8 : (q11EdgeS005G008082TAtanDown ^ 2) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082TAtanDown ^ 2)) = N3.frac (-5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G008082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-5135735388043811637025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH6)) = q11EdgeS005G008082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G008082TAtanDown ^ 2) 5 0 q11EdgeS005G008082TAtanH6 q11EdgeS005G008082TAtanH5
    q11EdgeS005G008082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_a123d427376dcd27 : q11EdgeS005G008082TAtanH4 = N3.frac (3278324385447835925708759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082TAtanH4_exact : hsum (-q11EdgeS005G008082TAtanDown ^ 2) 4 2 = q11EdgeS005G008082TAtanH4 := by
  have hBridge1 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71664045295 : Int) * (71664045295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082TAtanDown ^ 2) = (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) := pow_two q11EdgeS005G008082TAtanDown
  have hBridge8 : (q11EdgeS005G008082TAtanDown ^ 2) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082TAtanDown ^ 2)) = N3.frac (-5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G008082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-5135735388043811637025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-5135735388043811637025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH5) = N3.frac (-5135735388043811637025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-5135735388043811637025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3278324385447835925708759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH5)) = N3.frac (3278324385447835925708759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082TAtanH4 = N3.frac (3278324385447835925708759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a123d427376dcd27
  have hInt23 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (3278324385447835925708759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3278324385447835925708759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH5)) = q11EdgeS005G008082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G008082TAtanDown ^ 2) 4 1 q11EdgeS005G008082TAtanH5 q11EdgeS005G008082TAtanH4
    q11EdgeS005G008082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_b578e6d4f440449e : q11EdgeS005G008082TAtanH3 = N3.frac (8925185135066141782737360286929414391014884195839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082TAtanH3_exact : hsum (-q11EdgeS005G008082TAtanDown ^ 2) 3 3 = q11EdgeS005G008082TAtanH3 := by
  have hBridge1 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71664045295 : Int) * (71664045295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082TAtanDown ^ 2) = (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) := pow_two q11EdgeS005G008082TAtanDown
  have hBridge8 : (q11EdgeS005G008082TAtanDown ^ 2) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082TAtanDown ^ 2)) = N3.frac (-5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082TAtanH4 = N3.frac (3278324385447835925708759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a123d427376dcd27
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-5135735388043811637025 : Int) * (3278324385447835925708759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-16836606559831431949705659357512399015171201975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH4) = N3.frac (-16836606559831431949705659357512399015171201975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-16836606559831431949705659357512399015171201975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8925185135066141782737360286929414391014884195839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH4)) = N3.frac (8925185135066141782737360286929414391014884195839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082TAtanH3 = N3.frac (8925185135066141782737360286929414391014884195839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b578e6d4f440449e
  have hInt23 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (8925185135066141782737360286929414391014884195839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8925185135066141782737360286929414391014884195839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH4)) = q11EdgeS005G008082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G008082TAtanDown ^ 2) 3 2 q11EdgeS005G008082TAtanH4 q11EdgeS005G008082TAtanH3
    q11EdgeS005G008082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_d2fa6bd21e371ded : q11EdgeS005G008082TAtanH2 = N3.frac (18902453927588433963540402689539706039265228014084375380019054611954953637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082TAtanH2_exact : hsum (-q11EdgeS005G008082TAtanDown ^ 2) 2 4 = q11EdgeS005G008082TAtanH2 := by
  have hBridge1 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71664045295 : Int) * (71664045295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082TAtanDown ^ 2) = (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) := pow_two q11EdgeS005G008082TAtanDown
  have hBridge8 : (q11EdgeS005G008082TAtanDown ^ 2) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082TAtanDown ^ 2)) = N3.frac (-5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082TAtanH3 = N3.frac (8925185135066141782737360286929414391014884195839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b578e6d4f440449e
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-5135735388043811637025 : Int) * (8925185135066141782737360286929414391014884195839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-45837389143001771045748112138441702985849211354387230178292507283338975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH3) = N3.frac (-45837389143001771045748112138441702985849211354387230178292507283338975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-45837389143001771045748112138441702985849211354387230178292507283338975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18902453927588433963540402689539706039265228014084375380019054611954953637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH3)) = N3.frac (18902453927588433963540402689539706039265228014084375380019054611954953637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082TAtanH2 = N3.frac (18902453927588433963540402689539706039265228014084375380019054611954953637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d2fa6bd21e371ded
  have hInt23 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (18902453927588433963540402689539706039265228014084375380019054611954953637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18902453927588433963540402689539706039265228014084375380019054611954953637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH3)) = q11EdgeS005G008082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G008082TAtanDown ^ 2) 2 3 q11EdgeS005G008082TAtanH3 q11EdgeS005G008082TAtanH2
    q11EdgeS005G008082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_5f4a19911943a9cc : q11EdgeS005G008082TAtanH1 = N3.frac (1907978951632901975709850300083864138922328519566232982357001479182972099782138305547703206112191) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082TAtanH1_exact : hsum (-q11EdgeS005G008082TAtanDown ^ 2) 1 5 = q11EdgeS005G008082TAtanH1 := by
  have hBridge1 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71664045295 : Int) * (71664045295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082TAtanDown ^ 2) = (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) := pow_two q11EdgeS005G008082TAtanDown
  have hBridge8 : (q11EdgeS005G008082TAtanDown ^ 2) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082TAtanDown ^ 2)) = N3.frac (-5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082TAtanH2 = N3.frac (18902453927588433963540402689539706039265228014084375380019054611954953637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d2fa6bd21e371ded
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-5135735388043811637025 : Int) * (18902453927588433963540402689539706039265228014084375380019054611954953637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-19415600311356731451282567592567651988705639279027915524899346625358980902736565762078989521985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH2) = N3.frac (-19415600311356731451282567592567651988705639279027915524899346625358980902736565762078989521985) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-19415600311356731451282567592567651988705639279027915524899346625358980902736565762078989521985 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1907978951632901975709850300083864138922328519566232982357001479182972099782138305547703206112191 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH2)) = N3.frac (1907978951632901975709850300083864138922328519566232982357001479182972099782138305547703206112191) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082TAtanH1 = N3.frac (1907978951632901975709850300083864138922328519566232982357001479182972099782138305547703206112191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5f4a19911943a9cc
  have hInt23 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (1907978951632901975709850300083864138922328519566232982357001479182972099782138305547703206112191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1907978951632901975709850300083864138922328519566232982357001479182972099782138305547703206112191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH2)) = q11EdgeS005G008082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G008082TAtanDown ^ 2) 1 4 q11EdgeS005G008082TAtanH2 q11EdgeS005G008082TAtanH1
    q11EdgeS005G008082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_6d2cb4c153f641e5 : q11EdgeS005G008082TAtanH0 = N3.frac (1737758903800944115279931511182839233728784683779671658247732035509028308691803137784137483733883336767451840552568431457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082TAtanH0_exact : hsum (-q11EdgeS005G008082TAtanDown ^ 2) 0 6 = q11EdgeS005G008082TAtanH0 := by
  have hBridge1 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71664045295 : Int) * (71664045295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G008082TAtanDown ^ 2) = (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) := pow_two q11EdgeS005G008082TAtanDown
  have hBridge8 : (q11EdgeS005G008082TAtanDown ^ 2) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G008082TAtanDown ^ 2)) = N3.frac (-5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G008082TAtanH1 = N3.frac (1907978951632901975709850300083864138922328519566232982357001479182972099782138305547703206112191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5f4a19911943a9cc
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-5135735388043811637025 : Int) * (1907978951632901975709850300083864138922328519566232982357001479182972099782138305547703206112191 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-9798875021543826743068475338730325754111912344011832369110673556077943317641147253308053202772441733603724073519471775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH1) = N3.frac (-9798875021543826743068475338730325754111912344011832369110673556077943317641147253308053202772441733603724073519471775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-9798875021543826743068475338730325754111912344011832369110673556077943317641147253308053202772441733603724073519471775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1737758903800944115279931511182839233728784683779671658247732035509028308691803137784137483733883336767451840552568431457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH1)) = N3.frac (1737758903800944115279931511182839233728784683779671658247732035509028308691803137784137483733883336767451840552568431457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G008082TAtanH0 = N3.frac (1737758903800944115279931511182839233728784683779671658247732035509028308691803137784137483733883336767451840552568431457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d2cb4c153f641e5
  have hInt23 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (1737758903800944115279931511182839233728784683779671658247732035509028308691803137784137483733883336767451840552568431457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1737758903800944115279931511182839233728784683779671658247732035509028308691803137784137483733883336767451840552568431457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G008082TAtanDown ^ 2)) * q11EdgeS005G008082TAtanH1)) = q11EdgeS005G008082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G008082TAtanDown ^ 2) 0 5 q11EdgeS005G008082TAtanH1 q11EdgeS005G008082TAtanH0
    q11EdgeS005G008082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G008082TAtanP0_exact : (q11EdgeS005G008082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G008082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G008082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G008082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_7d4981045563360c : q11EdgeS005G008082TAtanP1 = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082TAtanP1_exact : (q11EdgeS005G008082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G008082TAtanP1 := by
  have hBridge1 : q11EdgeS005G008082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G008082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (71664045295 : Int) * (71664045295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G008082TAtanDown ^ 2) = (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) := pow_two q11EdgeS005G008082TAtanDown
  have hBridge9 : (q11EdgeS005G008082TAtanDown ^ 2) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (5135735388043811637025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G008082TAtanP0 * (q11EdgeS005G008082TAtanDown ^ 2)) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G008082TAtanP1 = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7d4981045563360c
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5135735388043811637025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (5135735388043811637025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082TAtanP0 * (q11EdgeS005G008082TAtanDown ^ 2)) = q11EdgeS005G008082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082TAtanDown ^ 2) 0 q11EdgeS005G008082TAtanP0 q11EdgeS005G008082TAtanP1 q11EdgeS005G008082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_c9285c0027603a5d : q11EdgeS005G008082TAtanP2 = N3.frac (26375777976005520493352926540938810350850625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082TAtanP2_exact : (q11EdgeS005G008082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G008082TAtanP2 := by
  have hBridge1 : q11EdgeS005G008082TAtanP1 = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7d4981045563360c
  have hBridge2 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (71664045295 : Int) * (71664045295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G008082TAtanDown ^ 2) = (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) := pow_two q11EdgeS005G008082TAtanDown
  have hBridge9 : (q11EdgeS005G008082TAtanDown ^ 2) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (5135735388043811637025 : Int) * (5135735388043811637025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (26375777976005520493352926540938810350850625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G008082TAtanP1 * (q11EdgeS005G008082TAtanDown ^ 2)) = N3.frac (26375777976005520493352926540938810350850625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G008082TAtanP2 = N3.frac (26375777976005520493352926540938810350850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c9285c0027603a5d
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26375777976005520493352926540938810350850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (26375777976005520493352926540938810350850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082TAtanP1 * (q11EdgeS005G008082TAtanDown ^ 2)) = q11EdgeS005G008082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082TAtanDown ^ 2) 1 q11EdgeS005G008082TAtanP1 q11EdgeS005G008082TAtanP2 q11EdgeS005G008082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_6fe4cfa50d890556 : q11EdgeS005G008082TAtanP3 = N3.frac (135459016338558132492008586632914856404317350676244280482494390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082TAtanP3_exact : (q11EdgeS005G008082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G008082TAtanP3 := by
  have hBridge1 : q11EdgeS005G008082TAtanP2 = N3.frac (26375777976005520493352926540938810350850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c9285c0027603a5d
  have hBridge2 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (71664045295 : Int) * (71664045295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G008082TAtanDown ^ 2) = (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) := pow_two q11EdgeS005G008082TAtanDown
  have hBridge9 : (q11EdgeS005G008082TAtanDown ^ 2) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (26375777976005520493352926540938810350850625 : Int) * (5135735388043811637025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (135459016338558132492008586632914856404317350676244280482494390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G008082TAtanP2 * (q11EdgeS005G008082TAtanDown ^ 2)) = N3.frac (135459016338558132492008586632914856404317350676244280482494390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G008082TAtanP3 = N3.frac (135459016338558132492008586632914856404317350676244280482494390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6fe4cfa50d890556
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135459016338558132492008586632914856404317350676244280482494390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (135459016338558132492008586632914856404317350676244280482494390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082TAtanP2 * (q11EdgeS005G008082TAtanDown ^ 2)) = q11EdgeS005G008082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082TAtanDown ^ 2) 2 q11EdgeS005G008082TAtanP2 q11EdgeS005G008082TAtanP3 q11EdgeS005G008082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_a94a244717fe1034 : q11EdgeS005G008082TAtanP4 = N3.frac (695681663839537871189989578983126332537335586456909430617281409151039273608661062890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082TAtanP4_exact : (q11EdgeS005G008082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G008082TAtanP4 := by
  have hBridge1 : q11EdgeS005G008082TAtanP3 = N3.frac (135459016338558132492008586632914856404317350676244280482494390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6fe4cfa50d890556
  have hBridge2 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (71664045295 : Int) * (71664045295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G008082TAtanDown ^ 2) = (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) := pow_two q11EdgeS005G008082TAtanDown
  have hBridge9 : (q11EdgeS005G008082TAtanDown ^ 2) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (135459016338558132492008586632914856404317350676244280482494390625 : Int) * (5135735388043811637025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (695681663839537871189989578983126332537335586456909430617281409151039273608661062890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G008082TAtanP3 * (q11EdgeS005G008082TAtanDown ^ 2)) = N3.frac (695681663839537871189989578983126332537335586456909430617281409151039273608661062890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G008082TAtanP4 = N3.frac (695681663839537871189989578983126332537335586456909430617281409151039273608661062890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a94a244717fe1034
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (695681663839537871189989578983126332537335586456909430617281409151039273608661062890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (695681663839537871189989578983126332537335586456909430617281409151039273608661062890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082TAtanP3 * (q11EdgeS005G008082TAtanDown ^ 2)) = q11EdgeS005G008082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082TAtanDown ^ 2) 3 q11EdgeS005G008082TAtanP3 q11EdgeS005G008082TAtanP4 q11EdgeS005G008082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_918572c7f02de801 : q11EdgeS005G008082TAtanP5 = N3.frac (3572836939793913551177701053191179989134591502079328493906568439109003189239820930041938706321114759775390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082TAtanP5_exact : (q11EdgeS005G008082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G008082TAtanP5 := by
  have hBridge1 : q11EdgeS005G008082TAtanP4 = N3.frac (695681663839537871189989578983126332537335586456909430617281409151039273608661062890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a94a244717fe1034
  have hBridge2 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (71664045295 : Int) * (71664045295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G008082TAtanDown ^ 2) = (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) := pow_two q11EdgeS005G008082TAtanDown
  have hBridge9 : (q11EdgeS005G008082TAtanDown ^ 2) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (695681663839537871189989578983126332537335586456909430617281409151039273608661062890625 : Int) * (5135735388043811637025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3572836939793913551177701053191179989134591502079328493906568439109003189239820930041938706321114759775390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G008082TAtanP4 * (q11EdgeS005G008082TAtanDown ^ 2)) = N3.frac (3572836939793913551177701053191179989134591502079328493906568439109003189239820930041938706321114759775390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G008082TAtanP5 = N3.frac (3572836939793913551177701053191179989134591502079328493906568439109003189239820930041938706321114759775390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_918572c7f02de801
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3572836939793913551177701053191179989134591502079328493906568439109003189239820930041938706321114759775390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3572836939793913551177701053191179989134591502079328493906568439109003189239820930041938706321114759775390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082TAtanP4 * (q11EdgeS005G008082TAtanDown ^ 2)) = q11EdgeS005G008082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082TAtanDown ^ 2) 4 q11EdgeS005G008082TAtanP4 q11EdgeS005G008082TAtanP5 q11EdgeS005G008082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_7318af039e903c30 : q11EdgeS005G008082TAtanP6 = N3.frac (18349145107409759086951831094167239599492349267768291096193454971106805369101373631335999358443283700016231317284586984590087890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082TAtanP6_exact : (q11EdgeS005G008082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G008082TAtanP6 := by
  have hBridge1 : q11EdgeS005G008082TAtanP5 = N3.frac (3572836939793913551177701053191179989134591502079328493906568439109003189239820930041938706321114759775390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_918572c7f02de801
  have hBridge2 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (71664045295 : Int) * (71664045295 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5135735388043811637025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G008082TAtanDown ^ 2) = (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanDown) := pow_two q11EdgeS005G008082TAtanDown
  have hBridge9 : (q11EdgeS005G008082TAtanDown ^ 2) = N3.frac (5135735388043811637025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (3572836939793913551177701053191179989134591502079328493906568439109003189239820930041938706321114759775390625 : Int) * (5135735388043811637025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (18349145107409759086951831094167239599492349267768291096193454971106805369101373631335999358443283700016231317284586984590087890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G008082TAtanP5 * (q11EdgeS005G008082TAtanDown ^ 2)) = N3.frac (18349145107409759086951831094167239599492349267768291096193454971106805369101373631335999358443283700016231317284586984590087890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G008082TAtanP6 = N3.frac (18349145107409759086951831094167239599492349267768291096193454971106805369101373631335999358443283700016231317284586984590087890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7318af039e903c30
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18349145107409759086951831094167239599492349267768291096193454971106805369101373631335999358443283700016231317284586984590087890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (18349145107409759086951831094167239599492349267768291096193454971106805369101373631335999358443283700016231317284586984590087890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G008082TAtanP5 * (q11EdgeS005G008082TAtanDown ^ 2)) = q11EdgeS005G008082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G008082TAtanDown ^ 2) 5 q11EdgeS005G008082TAtanP5 q11EdgeS005G008082TAtanP6 q11EdgeS005G008082TAtanP5_exact hBridge19
def q11EdgeS005G008082TAtanSeries : QI := ⟨((489298468117912000982337709842130396123866039440869562876263286667033415632565223740452293269115267923503757727218092712650701014507307038107860810083204805 : Rat) / (9009 * 2 ^ 507)), ((489298468123167639944496207300180844423784832797709053393393779820035613993256197259857731003713485405846858943955295523743120005395805388462865339175534907 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS005G008082TAtanShifted : QI := ⟨((1391569612292154190249531526546999376927282077364904115543782173052390781864970958692609269447427360785563050342323086695905629836866756557677159165759018597983472400087177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1391569612294660274198588730976781815248208859535254967620649952956604139127016442247024128558350107803736198445199274898629742477468659758474919855929655220779641632573303 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G008082TAtanPositive : QI := ⟨((1435746425115068354948502165979443582326184794509169661027760975592299322077170771206174839666733797407039781290866776665118941050330668294150052309428614327985607358167177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1435746425117574438906558996869960988331116955701346636384145274110038671370605101176354490456065270336145357452142644601660295554123852219960642059725557562725574413240183 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G008082TAtanValue : QI := ⟨((877047450713 : Rat) / 1099511627776), ((877047450715 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d373069332473dfe : q11EdgeS005G008082TAtanSeries.lo = N3.frac (489298468117912000982337709842130396123866039440869562876263286667033415632565223740452293269115267923503757727218092712650701014507307038107860810083204805) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_c282ec3456550a20 : q11EdgeS005G008082TAtanSeries.hi = N3.frac (489298468123167639944496207300180844423784832797709053393393779820035613993256197259857731003713485405846858943955295523743120005395805388462865339175534907) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G008082TAtanSeries_exact : atser q11EdgeS005G008082TAtanRatio = q11EdgeS005G008082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G008082TAtanRatio q11EdgeS005G008082TAtanDown q11EdgeS005G008082TAtanUp q11EdgeS005G008082TAtanH0 q11EdgeS005G008082TAtanP6 q11EdgeS005G008082TAtanSeries
    q11EdgeS005G008082TAtanDown_exact q11EdgeS005G008082TAtanUp_exact q11EdgeS005G008082TAtanH0_exact q11EdgeS005G008082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G008082TAtanSeries.lo = N3.frac (489298468117912000982337709842130396123866039440869562876263286667033415632565223740452293269115267923503757727218092712650701014507307038107860810083204805) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d373069332473dfe
      have hBridge3 : q11EdgeS005G008082TAtanSeries.hi = N3.frac (489298468123167639944496207300180844423784832797709053393393779820035613993256197259857731003713485405846858943955295523743120005395805388462865339175534907) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c282ec3456550a20
      have hBridge4 : q11EdgeS005G008082TAtanDown = N3.frac (71664045295) (549755813888) := by simp only [q11EdgeS005G008082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G008082TAtanUp = N3.frac (143328090591) (1099511627776) := by simp only [q11EdgeS005G008082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G008082TAtanH0 = N3.frac (1737758903800944115279931511182839233728784683779671658247732035509028308691803137784137483733883336767451840552568431457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d2cb4c153f641e5
      have hBridge7 : q11EdgeS005G008082TAtanP6 = N3.frac (18349145107409759086951831094167239599492349267768291096193454971106805369101373631335999358443283700016231317284586984590087890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7318af039e903c30
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 549755813888 ≤ (71664045295 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G008082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt15 : (71664045295 : Int) * (1737758903800944115279931511182839233728784683779671658247732035509028308691803137784137483733883336767451840552568431457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (124534832793780406741184713421904789872642717323688641516893228923741553095526622261385554566812341172348407583090381900521550844815 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanH0) = N3.frac (124534832793780406741184713421904789872642717323688641516893228923741553095526622261385554566812341172348407583090381900521550844815) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (71664045295 : Int) * (18349145107409759086951831094167239599492349267768291096193454971106805369101373631335999358443283700016231317284586984590087890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1314973966101940615332353867015590468963137376931306896682352959131941016254030033362781689387570423766498393357080158069031525601781005859375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanP6) = N3.frac (1314973966101940615332353867015590468963137376931306896682352959131941016254030033362781689387570423766498393357080158069031525601781005859375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (1314973966101940615332353867015590468963137376931306896682352959131941016254030033362781689387570423766498393357080158069031525601781005859375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1314973966101940615332353867015590468963137376931306896682352959131941016254030033362781689387570423766498393357080158069031525601781005859375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (1314973966101940615332353867015590468963137376931306896682352959131941016254030033362781689387570423766498393357080158069031525601781005859375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt33 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt35 : ((124534832793780406741184713421904789872642717323688641516893228923741553095526622261385554566812341172348407583090381900521550844815 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1314973966101940615332353867015590468963137376931306896682352959131941016254030033362781689387570423766498393357080158069031525601781005859375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (489298468117912000982337709842130396123866039440869562876263286667033415632565223740452293269115267923503757727218092712650701014507307038107860810083204805 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanH0) - ((q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (489298468117912000982337709842130396123866039440869562876263286667033415632565223740452293269115267923503757727218092712650701014507307038107860810083204805) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt38 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt40 : ((124534832793780406741184713421904789872642717323688641516893228923741553095526622261385554566812341172348407583090381900521550844815 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1314973966101940615332353867015590468963137376931306896682352959131941016254030033362781689387570423766498393357080158069031525601781005859375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (489298468119734554899354999534981038583549647830852471280690078025835156833922093988980378895356083344994930334558459485843614113590984732591929284204298555 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanH0) + ((q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (489298468119734554899354999534981038583549647830852471280690078025835156833922093988980378895356083344994930334558459485843614113590984732591929284204298555) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((143328090591 : Int) * 549755813888 - (71664045295 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have hBridge46 : (q11EdgeS005G008082TAtanUp - q11EdgeS005G008082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt50 : ((489298468119734554899354999534981038583549647830852471280690078025835156833922093988980378895356083344994930334558459485843614113590984732591929284204298555 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (489298468123167639944496207300180844423784832797709053393393779820035613993256197259857731003713485405846858943955295523743120005395805388462865339175534907 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanH0) + ((q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G008082TAtanUp - q11EdgeS005G008082TAtanDown)) = N3.frac (489298468123167639944496207300180844423784832797709053393393779820035613993256197259857731003713485405846858943955295523743120005395805388462865339175534907) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt54 : (489298468117912000982337709842130396123866039440869562876263286667033415632565223740452293269115267923503757727218092712650701014507307038107860810083204805 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (489298468117912000982337709842130396123866039440869562876263286667033415632565223740452293269115267923503757727218092712650701014507307038107860810083204805 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanH0) - ((q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G008082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt58 : (489298468123167639944496207300180844423784832797709053393393779820035613993256197259857731003713485405846858943955295523743120005395805388462865339175534907 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (489298468123167639944496207300180844423784832797709053393393779820035613993256197259857731003713485405846858943955295523743120005395805388462865339175534907 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanH0) + ((q11EdgeS005G008082TAtanDown * q11EdgeS005G008082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G008082TAtanUp - q11EdgeS005G008082TAtanDown)) = q11EdgeS005G008082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_cce1622dad2ac4d6 : q11EdgeS005G008082TAtanShifted.lo = N3.frac (1391569612292154190249531526546999376927282077364904115543782173052390781864970958692609269447427360785563050342323086695905629836866756557677159165759018597983472400087177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_01264c33635d9dff : q11EdgeS005G008082TAtanShifted.hi = N3.frac (1391569612294660274198588730976781815248208859535254967620649952956604139127016442247024128558350107803736198445199274898629742477468659758474919855929655220779641632573303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G008082TAtanShifted_exact : atanS q11EdgeS005G008082TAtanReduced = q11EdgeS005G008082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G008082TAtanReduced q11EdgeS005G008082TAtanRatio q11EdgeS005G008082TAtanIndex q11EdgeS005G008082TAtanSeries q11EdgeS005G008082TAtanShifted
    q11EdgeS005G008082TAtanIndex_exact q11EdgeS005G008082TAtanRatio_exact q11EdgeS005G008082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G008082TAtanShifted.lo = N3.frac (1391569612292154190249531526546999376927282077364904115543782173052390781864970958692609269447427360785563050342323086695905629836866756557677159165759018597983472400087177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cce1622dad2ac4d6
      have hBridge3 : q11EdgeS005G008082TAtanShifted.hi = N3.frac (1391569612294660274198588730976781815248208859535254967620649952956604139127016442247024128558350107803736198445199274898629742477468659758474919855929655220779641632573303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01264c33635d9dff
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
      have hBridge22 : q11EdgeS005G008082TAtanSeries.lo = N3.frac (489298468117912000982337709842130396123866039440869562876263286667033415632565223740452293269115267923503757727218092712650701014507307038107860810083204805) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d373069332473dfe
      have hBridge23 : q11EdgeS005G008082TAtanSeries.hi = N3.frac (489298468123167639944496207300180844423784832797709053393393779820035613993256197259857731003713485405846858943955295523743120005395805388462865339175534907) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c282ec3456550a20
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((321750554396642193401 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (489298468117912000982337709842130396123866039440869562876263286667033415632565223740452293269115267923503757727218092712650701014507307038107860810083204805 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1391569612292154190249531526546999376927282077364904115543782173052390781864970958692609269447427360785563050342323086695905629836866756557677159165759018597983472400087177 : Int) * 500000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G008082TAtanSeries.lo) = N3.frac (1391569612292154190249531526546999376927282077364904115543782173052390781864970958692609269447427360785563050342323086695905629836866756557677159165759018597983472400087177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt32 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (489298468123167639944496207300180844423784832797709053393393779820035613993256197259857731003713485405846858943955295523743120005395805388462865339175534907 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1391569612294660274198588730976781815248208859535254967620649952956604139127016442247024128558350107803736198445199274898629742477468659758474919855929655220779641632573303 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G008082TAtanSeries.hi) = N3.frac (1391569612294660274198588730976781815248208859535254967620649952956604139127016442247024128558350107803736198445199274898629742477468659758474919855929655220779641632573303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (1391569612292154190249531526546999376927282077364904115543782173052390781864970958692609269447427360785563050342323086695905629836866756557677159165759018597983472400087177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1391569612292154190249531526546999376927282077364904115543782173052390781864970958692609269447427360785563050342323086695905629836866756557677159165759018597983472400087177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G008082TAtanSeries.lo) = q11EdgeS005G008082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt39 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt40 : (1391569612294660274198588730976781815248208859535254967620649952956604139127016442247024128558350107803736198445199274898629742477468659758474919855929655220779641632573303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1391569612294660274198588730976781815248208859535254967620649952956604139127016442247024128558350107803736198445199274898629742477468659758474919855929655220779641632573303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G008082TAtanSeries.hi) = q11EdgeS005G008082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G008082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_49ac013c3d4afd7e : q11EdgeS005G008082TAtanPositive.lo = N3.frac (1435746425115068354948502165979443582326184794509169661027760975592299322077170771206174839666733797407039781290866776665118941050330668294150052309428614327985607358167177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97641825f7c43d75 : q11EdgeS005G008082TAtanPositive.hi = N3.frac (1435746425117574438906558996869960988331116955701346636384145274110038671370605101176354490456065270336145357452142644601660295554123852219960642059725557562725574413240183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G008082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G008082TAtanPositive_exact : atanP q11EdgeS005G008082TAtanMagnitude = q11EdgeS005G008082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G008082TAtanMagnitude q11EdgeS005G008082TAtanReduced q11EdgeS005G008082TAtanShifted q11EdgeS005G008082TAtanPositive q11EdgeS005G008082TAtanReduced_exact q11EdgeS005G008082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G008082TAtanMagnitude = N3.frac (512424947) (500000000) := by simp only [q11EdgeS005G008082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082TAtanShifted.lo = N3.frac (1391569612292154190249531526546999376927282077364904115543782173052390781864970958692609269447427360785563050342323086695905629836866756557677159165759018597983472400087177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cce1622dad2ac4d6
  have hBridge3 : q11EdgeS005G008082TAtanShifted.hi = N3.frac (1391569612294660274198588730976781815248208859535254967620649952956604139127016442247024128558350107803736198445199274898629742477468659758474919855929655220779641632573303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01264c33635d9dff
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 500000000 < (512424947 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G008082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1391569612294660274198588730976781815248208859535254967620649952956604139127016442247024128558350107803736198445199274898629742477468659758474919855929655220779641632573303 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1435746425115068354948502165979443582326184794509169661027760975592299322077170771206174839666733797407039781290866776665118941050330668294150052309428614327985607358167177 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G008082TAtanShifted.hi) = N3.frac (1435746425115068354948502165979443582326184794509169661027760975592299322077170771206174839666733797407039781290866776665118941050330668294150052309428614327985607358167177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1391569612292154190249531526546999376927282077364904115543782173052390781864970958692609269447427360785563050342323086695905629836866756557677159165759018597983472400087177 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1435746425117574438906558996869960988331116955701346636384145274110038671370605101176354490456065270336145357452142644601660295554123852219960642059725557562725574413240183 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G008082TAtanShifted.lo) = N3.frac (1435746425117574438906558996869960988331116955701346636384145274110038671370605101176354490456065270336145357452142644601660295554123852219960642059725557562725574413240183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G008082TAtanPositive.lo = N3.frac (1435746425115068354948502165979443582326184794509169661027760975592299322077170771206174839666733797407039781290866776665118941050330668294150052309428614327985607358167177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49ac013c3d4afd7e
  have hBridge46 : q11EdgeS005G008082TAtanPositive.hi = N3.frac (1435746425117574438906558996869960988331116955701346636384145274110038671370605101176354490456065270336145357452142644601660295554123852219960642059725557562725574413240183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97641825f7c43d75
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1435746425115068354948502165979443582326184794509169661027760975592299322077170771206174839666733797407039781290866776665118941050330668294150052309428614327985607358167177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1435746425115068354948502165979443582326184794509169661027760975592299322077170771206174839666733797407039781290866776665118941050330668294150052309428614327985607358167177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G008082TAtanShifted.hi) = q11EdgeS005G008082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1435746425117574438906558996869960988331116955701346636384145274110038671370605101176354490456065270336145357452142644601660295554123852219960642059725557562725574413240183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1435746425117574438906558996869960988331116955701346636384145274110038671370605101176354490456065270336145357452142644601660295554123852219960642059725557562725574413240183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G008082TAtanShifted.lo) = q11EdgeS005G008082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G008082TAtanValue_exact : atanI q11LiteralS005G008082T = q11EdgeS005G008082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G008082T q11EdgeS005G008082TAtanMagnitude q11EdgeS005G008082TAtanPositive q11EdgeS005G008082TAtanValue q11EdgeS005G008082TAtanMagnitude_exact q11EdgeS005G008082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G008082T = N3.frac (512424947) (500000000) := by simp only [q11LiteralS005G008082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G008082TAtanPositive.lo = N3.frac (1435746425115068354948502165979443582326184794509169661027760975592299322077170771206174839666733797407039781290866776665118941050330668294150052309428614327985607358167177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49ac013c3d4afd7e
  have hBridge3 : q11EdgeS005G008082TAtanPositive.hi = N3.frac (1435746425117574438906558996869960988331116955701346636384145274110038671370605101176354490456065270336145357452142644601660295554123852219960642059725557562725574413240183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97641825f7c43d75
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 500000000 ≤ (512424947 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G008082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt10 : (877047450713 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1435746425115068354948502165979443582326184794509169661027760975592299322077170771206174839666733797407039781290866776665118941050330668294150052309428614327985607358167177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 469255136263077954733540908694951765400282695999614244459266193713411210103623779884011544275639497336946020615959434134257880454029606874732780146483497478395831204708352 rfl
  have hInt11 : (1435746425115068354948502165979443582326184794509169661027760975592299322077170771206174839666733797407039781290866776665118941050330668294150052309428614327985607358167177 : Int) * 1099511627776 < ((877047450713 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1330670155883915582067534895670272890503021026705584161818503089439547125578121402302474067404296449426502352022296710868307931571231715514026784370892502521604168795291647 rfl
  have hBridge12 : (rdn q11EdgeS005G008082TAtanPositive.lo) = N3.frac (877047450713) 1099511627776 := root129_rdn_cert (877047450713 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((877047450715 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1435746425117574438906558996869960988331116955701346636384145274110038671370605101176354490456065270336145357452142644601660295554123852219960642059725557562725574413240183 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1424798296182471460281217823673764746361101904460753615228992863871468489294007976226616987704254243416268699871494251137204493150527841093506651015119546286329696782123007 rfl
  have hInt15 : (1435746425117574438906558996869960988331116955701346636384145274110038671370605101176354490456065270336145357452142644601660295554123852219960642059725557562725574413240183 : Int) * 1099511627776 ≤ (877047450715 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 375126995964522076519857980691459909542201818244444791048776419281489846387737205959868623975681703347179672766761893865361318874733481295252913502256453713670303217876992 rfl
  have hBridge16 : (rup q11EdgeS005G008082TAtanPositive.hi) = N3.frac (877047450715) 1099511627776 := root129_rup_cert (877047450715 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G008082TAtanValue.lo = N3.frac (877047450713) (1099511627776) := by simp only [q11EdgeS005G008082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G008082TAtanValue.hi = N3.frac (877047450715) (1099511627776) := by simp only [q11EdgeS005G008082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (877047450713 : Int) * 1099511627776 = (877047450713 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G008082TAtanPositive.lo) = q11EdgeS005G008082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (877047450715 : Int) * 1099511627776 = (877047450715 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G008082TAtanPositive.hi) = q11EdgeS005G008082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G008082T : QI := ⟨((877047450713 : Rat) / 549755813888), ((877047450715 : Rat) / 549755813888)⟩
theorem q11EdgeS005G008082T_exact : smul 2 (atanI q11LiteralS005G008082T) = q11EdgeS005G008082T := by
  exact q11TFromAtan082_exact q11LiteralS005G008082T q11EdgeS005G008082TAtanValue q11EdgeS005G008082T q11EdgeS005G008082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G008082TAtanValue.lo = N3.frac (877047450713) (1099511627776) := by simp only [q11EdgeS005G008082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G008082TAtanValue.hi = N3.frac (877047450715) (1099511627776) := by simp only [q11EdgeS005G008082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G008082T.lo = N3.frac (877047450713) (549755813888) := by simp only [q11EdgeS005G008082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G008082T.hi = N3.frac (877047450715) (549755813888) := by simp only [q11EdgeS005G008082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (877047450713 : Int) * (549755813888 : Int) = (877047450713 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G008082TAtanValue.lo) = N3.frac (877047450713) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (877047450713 : Int) * 549755813888 = (877047450713 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G008082TAtanValue.lo) = q11EdgeS005G008082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (877047450715 : Int) * (549755813888 : Int) = (877047450715 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G008082TAtanValue.hi) = N3.frac (877047450715) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (877047450715 : Int) * 549755813888 = (877047450715 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G008082TAtanValue.hi) = q11EdgeS005G008082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
