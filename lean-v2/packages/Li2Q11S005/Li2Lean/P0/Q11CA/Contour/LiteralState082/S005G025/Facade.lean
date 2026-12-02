/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.Edges08_08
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

def q11EdgeS005G025082PE : List EV := [q11EdgeS005G025082P00, q11EdgeS005G025082P01, q11EdgeS005G025082P02, q11EdgeS005G025082P03, q11EdgeS005G025082P04, q11EdgeS005G025082P05, q11EdgeS005G025082P06, q11EdgeS005G025082P07, q11EdgeS005G025082P08]
def q11EdgeS005G025082FE : List EV := [q11EdgeS005G025082F00, q11EdgeS005G025082F01, q11EdgeS005G025082F02, q11EdgeS005G025082F03, q11EdgeS005G025082F04]
theorem q11EdgeS005G025082PE_exact : q11PEdges q11EdgeS005G025082X q11EdgeS005G025082Y = q11EdgeS005G025082PE := by
  change [edge (q11EdgeS005G025082X - pinnedEdge 0) q11EdgeS005G025082Y, edge (q11EdgeS005G025082X - pinnedEdge 1) q11EdgeS005G025082Y, edge (q11EdgeS005G025082X - pinnedEdge 2) q11EdgeS005G025082Y, edge (q11EdgeS005G025082X - pinnedEdge 3) q11EdgeS005G025082Y, edge (q11EdgeS005G025082X - pinnedEdge 4) q11EdgeS005G025082Y, edge (q11EdgeS005G025082X - pinnedEdge 5) q11EdgeS005G025082Y, edge (q11EdgeS005G025082X - pinnedEdge 6) q11EdgeS005G025082Y, edge (q11EdgeS005G025082X - pinnedEdge 7) q11EdgeS005G025082Y, edge (q11EdgeS005G025082X - pinnedEdge 8) q11EdgeS005G025082Y] = q11EdgeS005G025082PE
  rw [q11EdgeS005G025082P00_exact, q11EdgeS005G025082P01_exact, q11EdgeS005G025082P02_exact, q11EdgeS005G025082P03_exact, q11EdgeS005G025082P04_exact, q11EdgeS005G025082P05_exact, q11EdgeS005G025082P06_exact, q11EdgeS005G025082P07_exact, q11EdgeS005G025082P08_exact]
  rfl
theorem q11EdgeS005G025082FE_exact : q11FEdges q11EdgeS005G025082X q11EdgeS005G025082Y = q11EdgeS005G025082FE := by
  change [edge (q11EdgeS005G025082X + frequencyEdge 0) q11EdgeS005G025082Y, edge (q11EdgeS005G025082X + frequencyEdge 1) q11EdgeS005G025082Y, edge (q11EdgeS005G025082X + frequencyEdge 2) q11EdgeS005G025082Y, edge (q11EdgeS005G025082X + frequencyEdge 3) q11EdgeS005G025082Y, edge (q11EdgeS005G025082X + frequencyEdge 4) q11EdgeS005G025082Y] = q11EdgeS005G025082FE
  rw [q11EdgeS005G025082F00_exact, q11EdgeS005G025082F01_exact, q11EdgeS005G025082F02_exact, q11EdgeS005G025082F03_exact, q11EdgeS005G025082F04_exact]
  rfl
def q11EdgeS005G025082W : QI := ⟨((-9070293137822291882728352835528676059251191625773343 : Rat) / 4146085824511058673527685120000000000000000000000000), ((-6046862089727624832296183207854764563072011631454953 : Rat) / 2764057216340705782351790080000000000000000000000000)⟩
def q11EdgeS005G025082D : QI := ⟨((29433145985946655238315451842236953344280728333 : Rat) / 11321578358131530884512932167680000000000000000), ((29433146023630462300681219159114826163520927757 : Rat) / 11321578358131530884512932167680000000000000000)⟩
theorem q11EdgeS005G025082WCore_exact : q11WIcore q11EdgeS005G025082X q11EdgeS005G025082PE q11EdgeS005G025082FE q11EdgeS005G025082E0 q11EdgeS005G025082E2 q11LiteralS005G025082FS48 = q11EdgeS005G025082W := by
  exact q11WICore082_exact q11EdgeS005G025082X q11EdgeS005G025082PE q11EdgeS005G025082FE q11EdgeS005G025082E0 q11EdgeS005G025082E2 q11LiteralS005G025082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G025082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G025082X = (Li2Lean.P0.Q11Data.N3.frac (6596613148117452733081) (41187662129710700845000)) := by unfold q11EdgeS005G025082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G025082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (28459974421) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (28459974423) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G025082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (65452337301) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (8181542163) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G025082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (96418592243) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (48209296339) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G025082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (59404862235) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (118809724475) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G025082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (65483442767) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (130966885537) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G025082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (66000832529) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (132001665061) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G025082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (30398269195) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (121593076785) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G025082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24948456049) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (49896912115) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G025082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16720383085) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (8360191543) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G025082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-132948714567) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-33237178641) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G025082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (53049683071) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (414450649) (2147483648))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G025082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (278585436975) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1114341747905) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G025082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2405522140055) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2405522140061) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G025082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3988009013519) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (249250563475) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G025082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-49830074581) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-49830074579) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G025082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-169638037017) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-339276074029) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G025082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-19564504007) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-156516032013) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G025082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((28459974421 : Int) * (137438953472) - (8360191543) * (1099511627776)) * (1099511627776) = (-38421557923) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (28459974421) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (8360191543) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-38421557923) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((28459974423 : Int) * (274877906944) - (16720383085) * (1099511627776)) * (1099511627776) = (-38421557917) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (28459974423) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (16720383085) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-38421557917) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-38421557923) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-38421557917) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((-49830074581 : Int) * (1099511627776) - (-339276074029) * (1099511627776)) * (137438953472) = (36180749931) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-49830074581) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-339276074029) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (36180749931) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((-49830074579 : Int) * (549755813888) - (-169638037017) * (1099511627776)) * (1099511627776) = (289445999455) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-49830074579) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-169638037017) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (289445999455) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082E0.g q11EdgeS005G025082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (36180749931) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (289445999455) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-38421557923 : Int) * (137438953472) + (36180749931) * (1099511627776)) * (1099511627776) = (251024441525) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-38421557923) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (36180749931) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (251024441525) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-38421557917 : Int) * (1099511627776) + (289445999455) * (1099511627776)) * (549755813888) = (125512220769) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-38421557917) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (289445999455) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (125512220769) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082E0.g q11EdgeS005G025082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (251024441525) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (125512220769) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (21594197002661763924623360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((6596613148117452733081 : Int) * (1257187716482548928405104471)) * (21594197002661763924623360000000000000000000000000) = (8293181020200538706967159547194672022470282705151) * (41187662129710700845000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (6596613148117452733081) (41187662129710700845000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8293181020200538706967159547194672022470282705151) (21594197002661763924623360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (2699274625332720490577920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((6596613148117452733081 : Int) * (157148464642155793327314923)) * (2699274625332720490577920000000000000000000000000) = (1036647628064915537999040379172498524517547067763) * (41187662129710700845000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (6596613148117452733081) (41187662129710700845000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1036647628064915537999040379172498524517547067763) (2699274625332720490577920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (41187662129710700845000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (41187662129710700845000) ≤ (6596613148117452733081) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (6596613148117452733081) (41187662129710700845000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G025082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8293181020200538706967159547194672022470282705151) (21594197002661763924623360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1036647628064915537999040379172498524517547067763) (2699274625332720490577920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0110 : ((-132948714567 : Int) * (1099511627776) - (-49830074579) * (1099511627776)) * (274877906944) = (-20779659997) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-132948714567) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-49830074579) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-20779659997) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-33237178641 : Int) * (1099511627776) - (-49830074581) * (274877906944)) * (1099511627776) = (-83118639983) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-33237178641) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-49830074581) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-83118639983) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F00.g q11EdgeS005G025082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-20779659997) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-83118639983) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (21594197002661763924623360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (21594197002661763924623360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((8293181020200538706967159547194672022470282705151 : Int) * (274877906944) + (-20779659997) * (21594197002661763924623360000000000000000000000000)) * (21594197002661763924623360000000000000000000000000) = (6660746909317395710118708700589371119149970205151) * (21594197002661763924623360000000000000000000000000) * (274877906944) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (8293181020200538706967159547194672022470282705151) (21594197002661763924623360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-20779659997) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (6660746909317395710118708700589371119149970205151) (21594197002661763924623360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (2699274625332720490577920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (168704664083295030661120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((1036647628064915537999040379172498524517547067763 : Int) * (1099511627776) + (-83118639983) * (2699274625332720490577920000000000000000000000000)) * (168704664083295030661120000000000000000000000000) = (52037085263549846452802193717896599343091930993) * (2699274625332720490577920000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (1036647628064915537999040379172498524517547067763) (2699274625332720490577920000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-83118639983) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (52037085263549846452802193717896599343091930993) (168704664083295030661120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G025082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F00.g q11EdgeS005G025082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6660746909317395710118708700589371119149970205151) (21594197002661763924623360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (52037085263549846452802193717896599343091930993) (168704664083295030661120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (21594197002661763924623360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (21594197002661763924623360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((6660746909317395710118708700589371119149970205151 : Int) * (2000000000000000000000) + (1693147180559945309417) * (21594197002661763924623360000000000000000000000000)) * (21594197002661763924623360000000000000000000000000) = (24941823795073789412653143660335888909343060765151) * (21594197002661763924623360000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (6660746909317395710118708700589371119149970205151) (21594197002661763924623360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (24941823795073789412653143660335888909343060765151) (21594197002661763924623360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (168704664083295030661120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (168704664083295030661120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((52037085263549846452802193717896599343091930993 : Int) * (1000000000000000000000) + (846573590279972654709) * (168704664083295030661120000000000000000000000000)) * (168704664083295030661120000000000000000000000000) = (194857998433521672253936819172957917094306010993) * (168704664083295030661120000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (52037085263549846452802193717896599343091930993) (168704664083295030661120000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (194857998433521672253936819172957917094306010993) (168704664083295030661120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G025082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F00.g q11EdgeS005G025082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24941823795073789412653143660335888909343060765151) (21594197002661763924623360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (194857998433521672253936819172957917094306010993) (168704664083295030661120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((28459974421 : Int) * (137438953472) - (8181542163) * (1099511627776)) * (1099511627776) = (-36992362883) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (28459974421) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (8181542163) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-36992362883) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((28459974423 : Int) * (1099511627776) - (65452337301) * (1099511627776)) * (549755813888) = (-18496181439) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (28459974423) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (65452337301) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-18496181439) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-36992362883) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-18496181439) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-36992362883)) * (103079215104000000000000) = (-258946540181) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-36992362883) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-258946540181) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-18496181439)) * (17179869184000000000000) = (-43157756691) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-18496181439) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-43157756691) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-258946540181) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-43157756691) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0221 : ((65452337301 : Int) * (549755813888) - (48209296339) * (1099511627776)) * (1099511627776) = (-30966255377) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (65452337301) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (48209296339) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-30966255377) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((8181542163 : Int) * (1099511627776) - (96418592243) * (137438953472)) * (1099511627776) = (-30966254939) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (8181542163) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (96418592243) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-30966254939) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-30966255377) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-30966254939) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-30966255377)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-30966255377) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-30966254939)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-30966254939) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((96418592243 : Int) * (1099511627776) - (118809724475) * (1099511627776)) * (137438953472) = (-2798891529) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (96418592243) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (118809724475) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2798891529) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((48209296339 : Int) * (549755813888) - (59404862235) * (549755813888)) * (68719476736) = (-1399445737) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (48209296339) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (59404862235) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-1399445737) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2798891529) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-1399445737) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (687194767360000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-2798891529)) * (687194767360000000000) = (-4019307365851210279) * (15000000000) * (137438953472) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-2798891529) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-4019307365851210279) (687194767360000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-1399445737)) * (1030792151040000000000) = (-6028960930303893461) * (15000000000) * (68719476736) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1399445737) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-6028960930303893461) (1030792151040000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4019307365851210279) (687194767360000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6028960930303893461) (1030792151040000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0325 : ((59404862235 : Int) * (1099511627776) - (130966885537) * (549755813888)) * (1099511627776) = (-12157161067) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (59404862235) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (130966885537) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-12157161067) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((118809724475 : Int) * (549755813888) - (65483442767) * (1099511627776)) * (1099511627776) = (-12157161059) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (118809724475) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (65483442767) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-12157161059) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12157161067) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-12157161059) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-12157161067)) * (412316860416000000000000) = (-2515792389534634182443) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-12157161067) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2515792389534634182443) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-12157161059)) * (412316860416000000000000) = (-2515792387879121106211) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-12157161059) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-2515792387879121106211) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2515792389534634182443) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2515792387879121106211) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0377 : ((65483442767 : Int) * (1099511627776) - (132001665061) * (549755813888)) * (1099511627776) = (-1034779527) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (65483442767) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (132001665061) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1034779527) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((130966885537 : Int) * (549755813888) - (66000832529) * (1099511627776)) * (1099511627776) = (-1034779521) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (130966885537) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (66000832529) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-1034779521) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P04.g q11EdgeS005G025082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1034779527) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-1034779521) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-1034779527)) * (2748779069440000000000) = (-1799510515056735033) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1034779527) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1799510515056735033) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-1034779521)) * (2748779069440000000000) = (-1799510504622567359) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1034779521) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1799510504622567359) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P04.g q11EdgeS005G025082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1799510515056735033) (2748779069440000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1799510504622567359) (2748779069440000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((66000832529 : Int) * (1099511627776) - (121593076785) * (549755813888)) * (1099511627776) = (10408588273) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (66000832529) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (121593076785) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10408588273) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((132001665061 : Int) * (274877906944) - (30398269195) * (1099511627776)) * (1099511627776) = (10408588281) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (132001665061) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (30398269195) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (10408588281) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P05.g q11EdgeS005G025082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10408588273) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (10408588281) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (10408588273)) * (103079215104000000000000) = (837003519332361745963) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10408588273) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (837003519332361745963) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (10408588281)) * (34359738368000000000000) = (279001173325226452737) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10408588281) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (279001173325226452737) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P05.g q11EdgeS005G025082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (837003519332361745963) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (279001173325226452737) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0478 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((30398269195 : Int) * (549755813888) - (49896912115) * (274877906944)) * (549755813888) = (10899626275) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (30398269195) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (49896912115) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (10899626275) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((121593076785 : Int) * (274877906944) - (24948456049) * (1099511627776)) * (1099511627776) = (21799252589) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (121593076785) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (24948456049) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (21799252589) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P06.g q11EdgeS005G025082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10899626275) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (21799252589) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (10899626275)) * (2061584302080000000000) = (40873598530814014949) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10899626275) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (40873598530814014949) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (21799252589)) * (103079215104000000000000) = (2043679930196950747411) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (21799252589) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2043679930196950747411) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P06.g q11EdgeS005G025082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (40873598530814014949) (2061584302080000000000)), (Li2Lean.P0.Q11Data.N3.frac (2043679930196950747411) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((24948456049 : Int) * (137438953472) - (8360191543) * (274877906944)) * (274877906944) = (8228072963) * (274877906944) * (137438953472) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (24948456049) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (8360191543) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (8228072963) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((49896912115 : Int) * (274877906944) - (16720383085) * (549755813888)) * (549755813888) = (16456145945) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (49896912115) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (16720383085) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (16456145945) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P07.g q11EdgeS005G025082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8228072963) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (16456145945) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (8228072963)) * (25769803776000000000000) = (771381840273021927037) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (8228072963) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (771381840273021927037) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (16456145945)) * (10307921510400000000000) = (308552736465458770811) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (16456145945) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (308552736465458770811) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P07.g q11EdgeS005G025082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (771381840273021927037) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (308552736465458770811) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0576 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((53049683071 : Int) * (274877906944) - (-33237178641) * (274877906944)) * (17179869184) = (5392928857) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (53049683071) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-33237178641) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (5392928857) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (2147483648 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((414450649 : Int) * (1099511627776) - (-132948714567) * (2147483648)) * (1099511627776) = (345147446855) * (2147483648) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (414450649) (2147483648)) - (Li2Lean.P0.Q11Data.N3.frac (-132948714567) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (345147446855) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F01.g q11EdgeS005G025082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5392928857) (17179869184)), (Li2Lean.P0.Q11Data.N3.frac (345147446855) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (3221225472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (5392928857)) * (3221225472000000000000) = (786877615871859705887) * (187500000000) * (17179869184) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (5392928857) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (786877615871859705887) (3221225472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (345147446855)) * (41231686041600000000000) = (10072033483364077032461) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (345147446855) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10072033483364077032461) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F01.g q11EdgeS005G025082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (786877615871859705887) (3221225472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (10072033483364077032461) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (2147483648 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((278585436975 : Int) * (2147483648) - (414450649) * (274877906944)) * (274877906944) = (225535753903) * (274877906944) * (2147483648) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (278585436975) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (414450649) (2147483648)) = (Li2Lean.P0.Q11Data.N3.frac (225535753903) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((1114341747905 : Int) * (274877906944) - (53049683071) * (1099511627776)) * (1099511627776) = (902143015621) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (1114341747905) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (53049683071) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (902143015621) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F02.g q11EdgeS005G025082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (225535753903) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (902143015621) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (225535753903)) * (82463372083200000000000) = (14706705575287827918643) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (225535753903) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (14706705575287827918643) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (902143015621)) * (329853488332800000000000) = (58826822301738182482801) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (902143015621) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (58826822301738182482801) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F02.g q11EdgeS005G025082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14706705575287827918643) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (58826822301738182482801) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((2405522140055 : Int) * (1099511627776) - (1114341747905) * (1099511627776)) * (549755813888) = (645590196075) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (2405522140055) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1114341747905) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (645590196075) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((2405522140061 : Int) * (274877906944) - (278585436975) * (1099511627776)) * (1099511627776) = (1291180392161) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (2405522140061) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (278585436975) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1291180392161) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F03.g q11EdgeS005G025082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (645590196075) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1291180392161) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (10995116277760000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (645590196075)) * (10995116277760000000000) = (57565433694348073527) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (645590196075) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (57565433694348073527) (10995116277760000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1291180392161)) * (549755813888000000000000) = (2878271684741924640829) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1291180392161) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2878271684741924640829) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F03.g q11EdgeS005G025082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (57565433694348073527) (10995116277760000000000)), (Li2Lean.P0.Q11Data.N3.frac (2878271684741924640829) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0708 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((3988009013519 : Int) * (1099511627776) - (2405522140061) * (1099511627776)) * (549755813888) = (791243436729) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (3988009013519) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2405522140061) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (791243436729) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((249250563475 : Int) * (1099511627776) - (2405522140055) * (68719476736)) * (1099511627776) = (1582486875545) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (249250563475) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (2405522140055) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1582486875545) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F04.g q11EdgeS005G025082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (791243436729) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1582486875545) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (791243436729)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (791243436729) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1582486875545)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1582486875545) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F04.g q11EdgeS005G025082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (168704664083295030661120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (2699274625332720490577920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((251024441525 : Int) * (168704664083295030661120000000000000000000000000) - (194857998433521672253936819172957917094306010993) * (1099511627776)) * (2699274625332720490577920000000000000000000000000) = (-2501469003016868530984855130985826334000839535263) * (1099511627776) * (168704664083295030661120000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (251024441525) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (194857998433521672253936819172957917094306010993) (168704664083295030661120000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2501469003016868530984855130985826334000839535263) (2699274625332720490577920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (21594197002661763924623360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (21594197002661763924623360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((125512220769 : Int) * (21594197002661763924623360000000000000000000000000) - (24941823795073789412653143660335888909343060765151) * (549755813888)) * (21594197002661763924623360000000000000000000000000) = (-20011752019462646111109569470382084893229779515151) * (549755813888) * (21594197002661763924623360000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (125512220769) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (24941823795073789412653143660335888909343060765151) (21594197002661763924623360000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-20011752019462646111109569470382084893229779515151) (21594197002661763924623360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082E0.g q11EdgeS005G025082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G025082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F00.g q11EdgeS005G025082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2501469003016868530984855130985826334000839535263) (2699274625332720490577920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-20011752019462646111109569470382084893229779515151) (21594197002661763924623360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (103079215104000000000000) + (-258946540181) * (1)) * (103079215104000000000000) = (-258946540181) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-258946540181) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-258946540181) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (17179869184000000000000) + (-43157756691) * (1)) * (17179869184000000000000) = (-43157756691) * (1) * (17179869184000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-43157756691) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-43157756691) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-258946540181) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-43157756691) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-258946540181 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (-258946540181) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-258946540181) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-258946540181) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-43157756691 : Int) * (1) + (0) * (17179869184000000000000)) * (17179869184000000000000) = (-43157756691) * (17179869184000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-43157756691) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-43157756691) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-258946540181) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-43157756691) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (687194767360000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-258946540181 : Int) * (687194767360000000000) + (-4019307365851210279) * (103079215104000000000000)) * (103079215104000000000000) = (-602896105136628082031) * (103079215104000000000000) * (687194767360000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-258946540181) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-4019307365851210279) (687194767360000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-602896105136628082031) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (1030792151040000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-43157756691 : Int) * (1030792151040000000000) + (-6028960930303893461) * (17179869184000000000000)) * (51539607552000000000000) = (-301448046644667943123) * (17179869184000000000000) * (1030792151040000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-43157756691) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-6028960930303893461) (1030792151040000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-301448046644667943123) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-602896105136628082031) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-301448046644667943123) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-602896105136628082031 : Int) * (412316860416000000000000) + (-2515792389534634182443) * (103079215104000000000000)) * (412316860416000000000000) = (-4927376810081146510567) * (103079215104000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-602896105136628082031) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-2515792389534634182443) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4927376810081146510567) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-301448046644667943123 : Int) * (412316860416000000000000) + (-2515792387879121106211) * (51539607552000000000000)) * (27487790694400000000000) = (-328491784069097643413) * (51539607552000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-301448046644667943123) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-2515792387879121106211) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-328491784069097643413) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4927376810081146510567) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-328491784069097643413) (27487790694400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-4927376810081146510567 : Int) * (2748779069440000000000) + (-1799510515056735033) * (412316860416000000000000)) * (412316860416000000000000) = (-5197303387339656765517) * (412316860416000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-4927376810081146510567) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1799510515056735033) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5197303387339656765517) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-328491784069097643413 : Int) * (2748779069440000000000) + (-1799510504622567359) * (27487790694400000000000)) * (27487790694400000000000) = (-346486889115323317003) * (27487790694400000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-328491784069097643413) (27487790694400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1799510504622567359) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-346486889115323317003) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P04.g q11EdgeS005G025082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5197303387339656765517) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-346486889115323317003) (27487790694400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-5197303387339656765517 : Int) * (103079215104000000000000) + (837003519332361745963) * (412316860416000000000000)) * (27487790694400000000000) = (-123285954000680652111) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-5197303387339656765517) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (837003519332361745963) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-123285954000680652111) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-346486889115323317003 : Int) * (34359738368000000000000) + (279001173325226452737) * (27487790694400000000000)) * (137438953472000000000000) = (-616429752275710774067) * (27487790694400000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-346486889115323317003) (27487790694400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (279001173325226452737) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-616429752275710774067) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P04.g q11EdgeS005G025082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P05.g q11EdgeS005G025082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-123285954000680652111) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (-616429752275710774067) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-123285954000680652111 : Int) * (2061584302080000000000) + (40873598530814014949) * (27487790694400000000000)) * (82463372083200000000000) = (1265086079230518641627) * (27487790694400000000000) * (2061584302080000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-123285954000680652111) (27487790694400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (40873598530814014949) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1265086079230518641627) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-616429752275710774067 : Int) * (103079215104000000000000) + (2043679930196950747411) * (137438953472000000000000)) * (412316860416000000000000) = (6325430463960670667443) * (137438953472000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-616429752275710774067) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2043679930196950747411) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6325430463960670667443) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P04.g q11EdgeS005G025082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P05.g q11EdgeS005G025082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P06.g q11EdgeS005G025082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1265086079230518641627) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (6325430463960670667443) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((1265086079230518641627 : Int) * (25769803776000000000000) + (771381840273021927037) * (82463372083200000000000)) * (412316860416000000000000) = (18667539840520944040727) * (82463372083200000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (1265086079230518641627) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (771381840273021927037) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (18667539840520944040727) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((6325430463960670667443 : Int) * (10307921510400000000000) + (308552736465458770811) * (412316860416000000000000)) * (137438953472000000000000) = (6222513307526340499961) * (412316860416000000000000) * (10307921510400000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (6325430463960670667443) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (308552736465458770811) (10307921510400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6222513307526340499961) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P04.g q11EdgeS005G025082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P05.g q11EdgeS005G025082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P06.g q11EdgeS005G025082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P07.g q11EdgeS005G025082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18667539840520944040727) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (6222513307526340499961) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (18667539840520944040727)) * (206158430208000000000000) = (18667539840520944040727) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (18667539840520944040727) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (18667539840520944040727) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (6222513307526340499961)) * (68719476736000000000000) = (6222513307526340499961) * (1) * (137438953472000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (6222513307526340499961) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6222513307526340499961) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P04.g q11EdgeS005G025082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P05.g q11EdgeS005G025082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P06.g q11EdgeS005G025082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P07.g q11EdgeS005G025082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18667539840520944040727) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (6222513307526340499961) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (2699274625332720490577920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (691014304085176445587947520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-2501469003016868530984855130985826334000839535263 : Int) * (68719476736000000000000) - (6222513307526340499961) * (2699274625332720490577920000000000000000000000000)) * (691014304085176445587947520000000000000000000000000) = (-702947054935410026243130071913731161906325516730453) * (2699274625332720490577920000000000000000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-2501469003016868530984855130985826334000839535263) (2699274625332720490577920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (6222513307526340499961) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-702947054935410026243130071913731161906325516730453) (691014304085176445587947520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (21594197002661763924623360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (2073042912255529336763842560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-20011752019462646111109569470382084893229779515151 : Int) * (206158430208000000000000) - (18667539840520944040727) * (21594197002661763924623360000000000000000000000000)) * (2073042912255529336763842560000000000000000000000000) = (-2108841163532547381851164443496945138352186519001371) * (21594197002661763924623360000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-20011752019462646111109569470382084893229779515151) (21594197002661763924623360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (18667539840520944040727) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2108841163532547381851164443496945138352186519001371) (2073042912255529336763842560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082E0.g q11EdgeS005G025082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G025082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F00.g q11EdgeS005G025082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P04.g q11EdgeS005G025082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P05.g q11EdgeS005G025082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P06.g q11EdgeS005G025082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P07.g q11EdgeS005G025082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-702947054935410026243130071913731161906325516730453) (691014304085176445587947520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2108841163532547381851164443496945138352186519001371) (2073042912255529336763842560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (3221225472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (3221225472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (3221225472000000000000) + (786877615871859705887) * (1)) * (3221225472000000000000) = (786877615871859705887) * (1) * (3221225472000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (786877615871859705887) (3221225472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (786877615871859705887) (3221225472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (41231686041600000000000) + (10072033483364077032461) * (1)) * (41231686041600000000000) = (10072033483364077032461) * (1) * (41231686041600000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (10072033483364077032461) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (10072033483364077032461) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F01.g q11EdgeS005G025082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (786877615871859705887) (3221225472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (10072033483364077032461) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (3221225472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((786877615871859705887 : Int) * (82463372083200000000000) + (14706705575287827918643) * (3221225472000000000000)) * (137438953472000000000000) = (58084620902679060648917) * (3221225472000000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (786877615871859705887) (3221225472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (14706705575287827918643) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (58084620902679060648917) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((10072033483364077032461 : Int) * (329853488332800000000000) + (58826822301738182482801) * (41231686041600000000000)) * (329853488332800000000000) = (139403090168650798742489) * (41231686041600000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (10072033483364077032461) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (58826822301738182482801) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (139403090168650798742489) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F01.g q11EdgeS005G025082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F02.g q11EdgeS005G025082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (58084620902679060648917) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (139403090168650798742489) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (10995116277760000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((58084620902679060648917 : Int) * (10995116277760000000000) + (57565433694348073527) * (137438953472000000000000)) * (274877906944000000000000) = (117608377647716823136009) * (137438953472000000000000) * (10995116277760000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (58084620902679060648917) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (57565433694348073527) (10995116277760000000000)) = (Li2Lean.P0.Q11Data.N3.frac (117608377647716823136009) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((139403090168650798742489 : Int) * (549755813888000000000000) + (2878271684741924640829) * (329853488332800000000000)) * (412316860416000000000000) = (176412566474369941908733) * (329853488332800000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (139403090168650798742489) (329853488332800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2878271684741924640829) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (176412566474369941908733) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F01.g q11EdgeS005G025082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F02.g q11EdgeS005G025082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F03.g q11EdgeS005G025082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (117608377647716823136009) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (176412566474369941908733) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((117608377647716823136009 : Int) * (1) + (0) * (274877906944000000000000)) * (274877906944000000000000) = (117608377647716823136009) * (274877906944000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (117608377647716823136009) (274877906944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (117608377647716823136009) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((176412566474369941908733 : Int) * (1) + (0) * (412316860416000000000000)) * (412316860416000000000000) = (176412566474369941908733) * (412316860416000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (176412566474369941908733) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (176412566474369941908733) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F01.g q11EdgeS005G025082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F02.g q11EdgeS005G025082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F03.g q11EdgeS005G025082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F04.g q11EdgeS005G025082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (117608377647716823136009) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (176412566474369941908733) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (691014304085176445587947520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (4146085824511058673527685120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-702947054935410026243130071913731161906325516730453 : Int) * (412316860416000000000000) - (176412566474369941908733) * (691014304085176445587947520000000000000000000000000)) * (4146085824511058673527685120000000000000000000000000) = (-5991613282586453923462736863862683469479795141398343) * (691014304085176445587947520000000000000000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-702947054935410026243130071913731161906325516730453) (691014304085176445587947520000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (176412566474369941908733) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5991613282586453923462736863862683469479795141398343) (4146085824511058673527685120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (2073042912255529336763842560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (8292171649022117347055370240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-2108841163532547381851164443496945138352186519001371 : Int) * (274877906944000000000000) - (117608377647716823136009) * (2073042912255529336763842560000000000000000000000000)) * (8292171649022117347055370240000000000000000000000000) = (-11983226560021972246864008626546353414415292706864859) * (2073042912255529336763842560000000000000000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-2108841163532547381851164443496945138352186519001371) (2073042912255529336763842560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (117608377647716823136009) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-11983226560021972246864008626546353414415292706864859) (8292171649022117347055370240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082E0.g q11EdgeS005G025082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G025082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F00.g q11EdgeS005G025082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P04.g q11EdgeS005G025082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P05.g q11EdgeS005G025082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P06.g q11EdgeS005G025082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P07.g q11EdgeS005G025082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F01.g q11EdgeS005G025082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F02.g q11EdgeS005G025082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F03.g q11EdgeS005G025082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F04.g q11EdgeS005G025082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5991613282586453923462736863862683469479795141398343) (4146085824511058673527685120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-11983226560021972246864008626546353414415292706864859) (8292171649022117347055370240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (549755813888) - (-156516032013) * (51539607552000000000000)) * (51539607552000000000000) = (19135391571644208314171) * (51539607552000000000000) * (549755813888) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-156516032013) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (19135391571644208314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (68719476736) - (-19564504007) * (103079215104000000000000)) * (103079215104000000000000) = (38270783151435469454039) * (103079215104000000000000) * (68719476736) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-19564504007) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (38270783151435469454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G025082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19135391571644208314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (38270783151435469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (19135391571644208314171)) * (25769803776000000000000) = (19135391571644208314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (19135391571644208314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19135391571644208314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (38270783151435469454039)) * (51539607552000000000000) = (38270783151435469454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (38270783151435469454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (38270783151435469454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G025082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19135391571644208314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (38270783151435469454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (4146085824511058673527685120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (4146085824511058673527685120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-5991613282586453923462736863862683469479795141398343 : Int) * (51539607552000000000000) - (38270783151435469454039) * (4146085824511058673527685120000000000000000000000000)) * (4146085824511058673527685120000000000000000000000000) = (-9070293137822291882728352835528676059251191625773343) * (4146085824511058673527685120000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-5991613282586453923462736863862683469479795141398343) (4146085824511058673527685120000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (38270783151435469454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9070293137822291882728352835528676059251191625773343) (4146085824511058673527685120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (8292171649022117347055370240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (2764057216340705782351790080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-11983226560021972246864008626546353414415292706864859 : Int) * (25769803776000000000000) - (19135391571644208314171) * (8292171649022117347055370240000000000000000000000000)) * (2764057216340705782351790080000000000000000000000000) = (-6046862089727624832296183207854764563072011631454953) * (8292171649022117347055370240000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-11983226560021972246864008626546353414415292706864859) (8292171649022117347055370240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (19135391571644208314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6046862089727624832296183207854764563072011631454953) (2764057216340705782351790080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082E0.g q11EdgeS005G025082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G025082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F00.g q11EdgeS005G025082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P04.g q11EdgeS005G025082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P05.g q11EdgeS005G025082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P06.g q11EdgeS005G025082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P07.g q11EdgeS005G025082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F01.g q11EdgeS005G025082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F02.g q11EdgeS005G025082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F03.g q11EdgeS005G025082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F04.g q11EdgeS005G025082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G025082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9070293137822291882728352835528676059251191625773343) (4146085824511058673527685120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6046862089727624832296183207854764563072011631454953) (2764057216340705782351790080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G025082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9070293137822291882728352835528676059251191625773343) (4146085824511058673527685120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6046862089727624832296183207854764563072011631454953) (2764057216340705782351790080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G025082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082E0.g q11EdgeS005G025082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G025082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F00.g q11EdgeS005G025082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P04.g q11EdgeS005G025082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P05.g q11EdgeS005G025082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P06.g q11EdgeS005G025082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P07.g q11EdgeS005G025082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F01.g q11EdgeS005G025082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F02.g q11EdgeS005G025082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F03.g q11EdgeS005G025082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F04.g q11EdgeS005G025082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G025082FS48.v))) q11EdgeS005G025082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082E0.g q11EdgeS005G025082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G025082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F00.g q11EdgeS005G025082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P00.g q11EdgeS005G025082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P01.g q11EdgeS005G025082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P02.g q11EdgeS005G025082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P03.g q11EdgeS005G025082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P04.g q11EdgeS005G025082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P05.g q11EdgeS005G025082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P06.g q11EdgeS005G025082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082P07.g q11EdgeS005G025082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F01.g q11EdgeS005G025082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F02.g q11EdgeS005G025082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F03.g q11EdgeS005G025082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G025082F04.g q11EdgeS005G025082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G025082FS48.v))) = q11EdgeS005G025082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G025082DCore_exact : q11DIcore q11EdgeS005G025082Xp q11EdgeS005G025082Yp q11EdgeS005G025082PE q11EdgeS005G025082FE q11EdgeS005G025082E0 q11EdgeS005G025082E2 q11LiteralS005G025082FS48 = q11EdgeS005G025082D := by
  refine q11DICore082_exact q11EdgeS005G025082Xp q11EdgeS005G025082Yp q11EdgeS005G025082PE q11EdgeS005G025082FE q11EdgeS005G025082E0 q11EdgeS005G025082E2 q11LiteralS005G025082FS48 q11EdgeGlobals082L11 q11EdgeS005G025082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G025082Xp = N3.frac (-6877934661514200000) (8237532425942140169) := by simp only [q11EdgeS005G025082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G025082Yp = N3.frac (-1428394925540750098701) (1647506485188428033800) := by simp only [q11EdgeS005G025082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G025082FS48.c0 = N3.frac (-83922406634618153548654913533092404733472473923130360939988228382861928422269953053571285129264835416524900940783652043268656289140495037369468693918836700005615762137917923078544909428167005403064282878065057545507994095086962516475527700690064814188365491904561853318088882246344562501440260629210746902892890224176360624713168498032189098141885598570457728111899843295117025222256293259179080443562869482967201442896114910804464025051775243152723689386899223698817057916596190947034489052367517037683117144097435668202161669555060818971939084600566386215002205010107487979220053486977455269590153692387517137842881600133695691741781386239709933445005245470807001358360883515809829382861471782013702025741782163637385401957183568688296782667444088856721716871394014152092055440642475734876337048162733235571028701478700682974528870626685864804503342229319623775440980696072682924690522856175371942403576959) (90836958248469507980035306098428606567358011680982404870622325417341827705733835408817071013401637858718752539791907076270969897206140924675332976773108970202463633737830716221514198531602234746901713601978732494274151253802083293237860391654258898875294649080995832555075808565332657936394487171432228362762760692787306138777764769855173895162318456960052069940204783864584704190472498804637323533966071794578419076555660230235214558455588730164153466592077493462206339369211136033765026680560161179151532882493577602208611020019293752311020453472352231175889497664853001524261411840319609460975942459935003185719061116676735681738003881286229727962700181022621394443837770367071360930864988050556281929373175890000997974879406577427854712480672725807653334039344366642759574991254290454111411817008977464865196537315867852759490967400890670326186286466562439440026098223428811549666623255824628057596423041) := by simp only [q11LiteralS005G025082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G025082FS48.c1 = N3.frac (710505719377795730597234885682753853087641681436710373873337213316803599742340037223670575644661324050647747431962046237363418931931546176913066765873686225807894102483522127442058748188823383641573888559128019835299128876812671405069670860016469456704942099905335958588950496199436353074086347378241515536325455968862498483890376812535654445858854176001805963020715184259233199009039532387225737709530241809672600790033277736868705891705990955845031198788846246435451162681848016612702250418670172471443774730000724301531746290585689572709830084312308878836733705861661774827894246703623360996348351876816836992863874378788555721066891371246527570545148330893580202663491395516898865428299624972143119415443003906824487425748506057147581459967268922680826871992561415865337665318342220522769829597013970525072101943224833665514678988821328986433072222066555272825221800973161463922570644786877424512106195205199359837356766071) (748272389045719925804996092870263200059719825831426502984854072565089503838613252685192711327504700783954513359177020934677789172104730244880244232451691490969442957640669526141810625676289224370527815369587005761342289559110306055186314860318351415421585371789823632572272679761755324752037333555333408222624395391090798612592576847347478269126748566497010849292967401646897664892838891294800461189914411235716138469176053496384518969330354041046398498959743545264645976346010255435405235211637816819599445375987624818968741235180691969918189469379654295929384183138767982969967516427136609449543416030226725468976502519590213048458435800432141280529336345002815769474811588222787465939094326386160048838787172320062744097500712788541768159726184388777666063434568619586061744707683777644739220135551230657026789833402471732006419115639948807072993488250283206231403376504808183364225127282986508065917247676800640162643233929) := by simp only [q11LiteralS005G025082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G025082FS48.s0 = N3.frac (-34761798694658933114032382466709925498469461929319011386273630804846899352393348086568691095021514798602540338246280444714866972059317014748618767147247486441611619428445182758560051849357944769476596958302830893219525414405961406376178145711081224590541000373706903626903975043232465856560769594149017616068395737348949226701529558838067540154356235916789032842303904842638171342916422384018769490398009487649600934581091664150541311125779279210973905895714287046132711210619862138101546586376930092575295237708181632133099923510888166048336301556899919573332086920194549142426776371772776113511971483165629755447091914119177889855028271260037788314703807281115788429668298831131207137921842161151845973840568366951860727828850038915133904252297499918031707270771670194656886697492444960160034587765475479019597196298417307215459823991893591451672257356861071707400634138203818676654272759683112928000000000) (90836958248469507980035306098428606567358011680982404870622325417341827705733835408817071013401637858718752539791907076270969897206140924675332976773108970202463633737830716221514198531602234746901713601978732494274151253802083293237860391654258898875294649080995832555075808565332657936394487171432228362762760692787306138777764769855173895162318456960052069940204783864584704190472498804637323533966071794578419076555660230235214558455588730164153466592077493462206339369211136033765026680560161179151532882493577602208611020019293752311020453472352231175889497664853001524261411840319609460975942459935003185719061116676735681738003881286229727962700181022621394443837770367071360930864988050556281929373175890000997974879406577427854712480672725807653334039344366642759574991254290454111411817008977464865196537315867852759490967400890670326186286466562439440026098223428811549666623255824628057596423041) := by simp only [q11LiteralS005G025082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G025082FS48.s1 = N3.frac (-234719387651787771246842946506946948856503677988985266978694176481628966256299993379921984096161626817604490683346550599466387830478148268285073849412347060707231850346715077318496640234204293489548552702273596642695677588830634660319096374389471965938724953942085977806924950511747679745315977071646615814485684097465538427629844982330608562686209600254915118719231805185423452286677029591701229265335206792200969836684541401694032996839482487355374528069358746935686963702624211163384066059539054839555103701089450114188705955794302498817836491076559903686441599237951449454500392129617820282588633743437753310576255500194393162209955236706235012918268469339906399108953139794679639776002132416546967569528070500337281751471537299729795093162191392977885729316970748348525136693018626353543712960511853361098656739372853657300297333570700574759462485689728603775256528995086392488476522689904757669414268641225661734000000000) (748272389045719925804996092870263200059719825831426502984854072565089503838613252685192711327504700783954513359177020934677789172104730244880244232451691490969442957640669526141810625676289224370527815369587005761342289559110306055186314860318351415421585371789823632572272679761755324752037333555333408222624395391090798612592576847347478269126748566497010849292967401646897664892838891294800461189914411235716138469176053496384518969330354041046398498959743545264645976346010255435405235211637816819599445375987624818968741235180691969918189469379654295929384183138767982969967516427136609449543416030226725468976502519590213048458435800432141280529336345002815769474811588222787465939094326386160048838787172320062744097500712788541768159726184388777666063434568619586061744707683777644739220135551230657026789833402471732006419115639948807072993488250283206231403376504808183364225127282986508065917247676800640162643233929) := by simp only [q11LiteralS005G025082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G025082FS48.v.lo = N3.frac (-19564504007) (68719476736) := by simp only [q11LiteralS005G025082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G025082FS48.v.hi = N3.frac (-156516032013) (549755813888) := by simp only [q11LiteralS005G025082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G025082FS48.d.lo = N3.frac (111909651025) (1099511627776) := by simp only [q11LiteralS005G025082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G025082FS48.d.hi = N3.frac (111909651885) (1099511627776) := by simp only [q11LiteralS005G025082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G025082P00.g.lo = N3.frac (28459974421) (1099511627776) := by simp only [q11EdgeS005G025082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G025082P00.g.hi = N3.frac (28459974423) (1099511627776) := by simp only [q11EdgeS005G025082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G025082P00.l.lo = N3.frac (-623082925391) (2199023255552) := by simp only [q11EdgeS005G025082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G025082P00.l.hi = N3.frac (-623082925389) (2199023255552) := by simp only [q11EdgeS005G025082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G025082P00.a.lo = N3.frac (-131449898239) (1099511627776) := by simp only [q11EdgeS005G025082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G025082P00.a.hi = N3.frac (-131449898237) (1099511627776) := by simp only [q11EdgeS005G025082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G025082PE.getD 0 dflt).g.lo = q11EdgeS005G025082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G025082PE.getD 0 dflt).g.lo = N3.frac (28459974421) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G025082PE.getD 0 dflt).g.hi = q11EdgeS005G025082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G025082PE.getD 0 dflt).g.hi = N3.frac (28459974423) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G025082PE.getD 0 dflt).l.lo = q11EdgeS005G025082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G025082PE.getD 0 dflt).l.lo = N3.frac (-623082925391) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G025082PE.getD 0 dflt).l.hi = q11EdgeS005G025082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G025082PE.getD 0 dflt).l.hi = N3.frac (-623082925389) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G025082PE.getD 0 dflt).a.lo = q11EdgeS005G025082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G025082PE.getD 0 dflt).a.lo = N3.frac (-131449898239) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G025082PE.getD 0 dflt).a.hi = q11EdgeS005G025082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G025082PE.getD 0 dflt).a.hi = N3.frac (-131449898237) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-6877934661514200000 : Int) * 1 < (0 : Int) * 8237532425942140169 := by decide +kernel
  have hBridge38 : q11EdgeS005G025082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-6877934661514200000 : Int) * (-623082925389 : Int) * (283039458953288272112823304192 : Int) = (66961307023916707005687871875 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) = N3.frac (66961307023916707005687871875) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-6877934661514200000 : Int) * (-623082925391 : Int) * (283039458953288272112823304192 : Int) = (66961307024131642463860190625 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) = N3.frac (66961307024131642463860190625) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1647506485188428033800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-1428394925540750098701 : Int) * 1 < (0 : Int) * 1647506485188428033800 := by decide +kernel
  have hBridge52 : q11EdgeS005G025082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-1428394925540750098701 : Int) * (-131449898237 : Int) * (1811452537301044941522069146828800 : Int) = (187762367604578792670894155890137 : Int) * 1647506485188428033800 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi) = N3.frac (187762367604578792670894155890137) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-1428394925540750098701 : Int) * (-131449898239 : Int) * (1811452537301044941522069146828800 : Int) = (187762367607435582521975656087539 : Int) * 1647506485188428033800 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo) = N3.frac (187762367607435582521975656087539) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((66961307023916707005687871875 : Int) * 1811452537301044941522069146828800 + (187762367604578792670894155890137 : Int) * 283039458953288272112823304192) * (1811452537301044941522069146828800 : Int) = (616314732557645717507296535890137 : Int) * 283039458953288272112823304192 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) = N3.frac (616314732557645717507296535890137) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((66961307024131642463860190625 : Int) * 1811452537301044941522069146828800 + (187762367607435582521975656087539 : Int) * 283039458953288272112823304192) * (1811452537301044941522069146828800 : Int) = (616314732561878094290680876087539 : Int) * 283039458953288272112823304192 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) = N3.frac (616314732561878094290680876087539) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G025082P01.g.lo = N3.frac (65452337301) (1099511627776) := by simp only [q11EdgeS005G025082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G025082P01.g.hi = N3.frac (8181542163) (137438953472) := by simp only [q11EdgeS005G025082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G025082P01.l.lo = N3.frac (-137913209227) (549755813888) := by simp only [q11EdgeS005G025082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G025082P01.l.hi = N3.frac (-275826418453) (1099511627776) := by simp only [q11EdgeS005G025082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G025082P01.a.lo = N3.frac (-153784356519) (549755813888) := by simp only [q11EdgeS005G025082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G025082P01.a.hi = N3.frac (-76892178259) (274877906944) := by simp only [q11EdgeS005G025082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G025082PE.getD 1 dflt).g.lo = q11EdgeS005G025082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G025082PE.getD 1 dflt).g.lo = N3.frac (65452337301) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G025082PE.getD 1 dflt).g.hi = q11EdgeS005G025082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G025082PE.getD 1 dflt).g.hi = N3.frac (8181542163) (137438953472) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G025082PE.getD 1 dflt).l.lo = q11EdgeS005G025082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G025082PE.getD 1 dflt).l.lo = N3.frac (-137913209227) (549755813888) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G025082PE.getD 1 dflt).l.hi = q11EdgeS005G025082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G025082PE.getD 1 dflt).l.hi = N3.frac (-275826418453) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G025082PE.getD 1 dflt).a.lo = q11EdgeS005G025082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G025082PE.getD 1 dflt).a.lo = N3.frac (-153784356519) (549755813888) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G025082PE.getD 1 dflt).a.hi = q11EdgeS005G025082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G025082PE.getD 1 dflt).a.hi = N3.frac (-76892178259) (274877906944) := hBridge89.trans hBridge78
  have hInt91 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-6877934661514200000 : Int) * (-275826418453 : Int) * (141519729476644136056411652096 : Int) = (29642438813112635059398946875 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge95 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) = N3.frac (29642438813112635059398946875) (141519729476644136056411652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-6877934661514200000 : Int) * (-137913209227 : Int) * (70759864738322068028205826048 : Int) = (14821219406610051394242553125 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge100 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) = N3.frac (14821219406610051394242553125) (70759864738322068028205826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1428394925540750098701 : Int) * (-76892178259 : Int) * (452863134325261235380517286707200 : Int) = (109832397238930388557889136341559 : Int) * 1647506485188428033800 * 274877906944 := by decide +kernel
  have hBridge105 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi) = N3.frac (109832397238930388557889136341559) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1428394925540750098701 : Int) * (-153784356519 : Int) * (905726268650522470761034573414400 : Int) = (219664794479289172041319022781819 : Int) * 1647506485188428033800 * 549755813888 := by decide +kernel
  have hBridge110 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo) = N3.frac (219664794479289172041319022781819) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((29642438813112635059398946875 : Int) * 452863134325261235380517286707200 + (109832397238930388557889136341559 : Int) * 141519729476644136056411652096) * (452863134325261235380517286707200 : Int) = (204688201440890820747965766341559 : Int) * 141519729476644136056411652096 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) = N3.frac (204688201440890820747965766341559) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((14821219406610051394242553125 : Int) * 905726268650522470761034573414400 + (219664794479289172041319022781819 : Int) * 70759864738322068028205826048) * (905726268650522470761034573414400 : Int) = (409376402883897829887623702781819 : Int) * 70759864738322068028205826048 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) = N3.frac (409376402883897829887623702781819) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G025082P02.g.lo = N3.frac (96418592243) (1099511627776) := by simp only [q11EdgeS005G025082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G025082P02.g.hi = N3.frac (48209296339) (549755813888) := by simp only [q11EdgeS005G025082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G025082P02.l.lo = N3.frac (-216223978313) (1099511627776) := by simp only [q11EdgeS005G025082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G025082P02.l.hi = N3.frac (-432447954077) (2199023255552) := by simp only [q11EdgeS005G025082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G025082P02.a.lo = N3.frac (-117237967093) (274877906944) := by simp only [q11EdgeS005G025082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G025082P02.a.hi = N3.frac (-234475934185) (549755813888) := by simp only [q11EdgeS005G025082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G025082PE.getD 2 dflt).g.lo = q11EdgeS005G025082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G025082PE.getD 2 dflt).g.lo = N3.frac (96418592243) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G025082PE.getD 2 dflt).g.hi = q11EdgeS005G025082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G025082PE.getD 2 dflt).g.hi = N3.frac (48209296339) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G025082PE.getD 2 dflt).l.lo = q11EdgeS005G025082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G025082PE.getD 2 dflt).l.lo = N3.frac (-216223978313) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G025082PE.getD 2 dflt).l.hi = q11EdgeS005G025082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G025082PE.getD 2 dflt).l.hi = N3.frac (-432447954077) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G025082PE.getD 2 dflt).a.lo = q11EdgeS005G025082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G025082PE.getD 2 dflt).a.lo = N3.frac (-117237967093) (274877906944) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G025082PE.getD 2 dflt).a.hi = q11EdgeS005G025082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G025082PE.getD 2 dflt).a.hi = N3.frac (-234475934185) (549755813888) := hBridge137.trans hBridge126
  have hInt139 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-6877934661514200000 : Int) * (-432447954077 : Int) * (283039458953288272112823304192 : Int) = (46474199572610926576303021875 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) = N3.frac (46474199572610926576303021875) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-6877934661514200000 : Int) * (-216223978313 : Int) * (141519729476644136056411652096 : Int) = (23237099923273084008461634375 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) = N3.frac (23237099923273084008461634375) (141519729476644136056411652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-1428394925540750098701 : Int) * (-234475934185 : Int) * (181145253730104494152206914682880 : Int) = (66984846910256179135709585998737 : Int) * 1647506485188428033800 * 549755813888 := by decide +kernel
  have hBridge153 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi) = N3.frac (66984846910256179135709585998737) (181145253730104494152206914682880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-1428394925540750098701 : Int) * (-117237967093 : Int) * (452863134325261235380517286707200 : Int) = (167462117276354645302044340046193 : Int) * 1647506485188428033800 * 274877906944 := by decide +kernel
  have hBridge158 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo) = N3.frac (167462117276354645302044340046193) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((46474199572610926576303021875 : Int) * 181145253730104494152206914682880 + (66984846910256179135709585998737 : Int) * 283039458953288272112823304192) * (181145253730104494152206914682880 : Int) = (96728334636727172144543519998737 : Int) * 283039458953288272112823304192 * 181145253730104494152206914682880 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) = N3.frac (96728334636727172144543519998737) (181145253730104494152206914682880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((23237099923273084008461634375 : Int) * 452863134325261235380517286707200 + (167462117276354645302044340046193 : Int) * 141519729476644136056411652096) * (452863134325261235380517286707200 : Int) = (241820837030828514129121570046193 : Int) * 141519729476644136056411652096 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) = N3.frac (241820837030828514129121570046193) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G025082P03.g.lo = N3.frac (59404862235) (549755813888) := by simp only [q11EdgeS005G025082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G025082P03.g.hi = N3.frac (118809724475) (1099511627776) := by simp only [q11EdgeS005G025082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G025082P03.l.lo = N3.frac (-69920593931) (549755813888) := by simp only [q11EdgeS005G025082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G025082P03.l.hi = N3.frac (-8740074241) (68719476736) := by simp only [q11EdgeS005G025082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G025082P03.a.lo = N3.frac (-611447487241) (1099511627776) := by simp only [q11EdgeS005G025082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G025082P03.a.hi = N3.frac (-611447487239) (1099511627776) := by simp only [q11EdgeS005G025082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G025082PE.getD 3 dflt).g.lo = q11EdgeS005G025082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G025082PE.getD 3 dflt).g.lo = N3.frac (59404862235) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G025082PE.getD 3 dflt).g.hi = q11EdgeS005G025082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G025082PE.getD 3 dflt).g.hi = N3.frac (118809724475) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G025082PE.getD 3 dflt).l.lo = q11EdgeS005G025082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G025082PE.getD 3 dflt).l.lo = N3.frac (-69920593931) (549755813888) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G025082PE.getD 3 dflt).l.hi = q11EdgeS005G025082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G025082PE.getD 3 dflt).l.hi = N3.frac (-8740074241) (68719476736) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G025082PE.getD 3 dflt).a.lo = q11EdgeS005G025082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G025082PE.getD 3 dflt).a.lo = N3.frac (-611447487241) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G025082PE.getD 3 dflt).a.hi = q11EdgeS005G025082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G025082PE.getD 3 dflt).a.hi = N3.frac (-611447487239) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (8844983092290258503525728256 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-6877934661514200000 : Int) * (-8740074241 : Int) * (8844983092290258503525728256 : Int) = (939275930724708023058159375 : Int) * 8237532425942140169 * 68719476736 := by decide +kernel
  have hBridge191 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) = N3.frac (939275930724708023058159375) (8844983092290258503525728256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-6877934661514200000 : Int) * (-69920593931 : Int) * (70759864738322068028205826048 : Int) = (7514207446120067371723753125 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge196 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) = N3.frac (7514207446120067371723753125) (70759864738322068028205826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-1428394925540750098701 : Int) * (-611447487239 : Int) * (1811452537301044941522069146828800 : Int) = (873388488006830151149967687976539 : Int) * 1647506485188428033800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi) = N3.frac (873388488006830151149967687976539) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-1428394925540750098701 : Int) * (-611447487241 : Int) * (1811452537301044941522069146828800 : Int) = (873388488009686941001049188173941 : Int) * 1647506485188428033800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo) = N3.frac (873388488009686941001049188173941) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (8844983092290258503525728256 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((939275930724708023058159375 : Int) * 1811452537301044941522069146828800 + (873388488006830151149967687976539 : Int) * 8844983092290258503525728256) * (1811452537301044941522069146828800 : Int) = (1065752198619250354272278727976539 : Int) * 8844983092290258503525728256 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) = N3.frac (1065752198619250354272278727976539) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((7514207446120067371723753125 : Int) * 1811452537301044941522069146828800 + (873388488009686941001049188173941 : Int) * 70759864738322068028205826048) * (1811452537301044941522069146828800 : Int) = (1065752198630360665717177268173941 : Int) * 70759864738322068028205826048 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) = N3.frac (1065752198630360665717177268173941) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G025082P04.g.lo = N3.frac (65483442767) (549755813888) := by simp only [q11EdgeS005G025082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G025082P04.g.hi = N3.frac (130966885537) (1099511627776) := by simp only [q11EdgeS005G025082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G025082P04.l.lo = N3.frac (-26758840333) (549755813888) := by simp only [q11EdgeS005G025082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G025082P04.l.hi = N3.frac (-53517680665) (1099511627776) := by simp only [q11EdgeS005G025082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G025082P04.a.lo = N3.frac (-367126990611) (549755813888) := by simp only [q11EdgeS005G025082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G025082P04.a.hi = N3.frac (-183563495305) (274877906944) := by simp only [q11EdgeS005G025082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G025082PE.getD 4 dflt).g.lo = q11EdgeS005G025082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G025082PE.getD 4 dflt).g.lo = N3.frac (65483442767) (549755813888) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G025082PE.getD 4 dflt).g.hi = q11EdgeS005G025082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G025082PE.getD 4 dflt).g.hi = N3.frac (130966885537) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G025082PE.getD 4 dflt).l.lo = q11EdgeS005G025082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G025082PE.getD 4 dflt).l.lo = N3.frac (-26758840333) (549755813888) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G025082PE.getD 4 dflt).l.hi = q11EdgeS005G025082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G025082PE.getD 4 dflt).l.hi = N3.frac (-53517680665) (1099511627776) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G025082PE.getD 4 dflt).a.lo = q11EdgeS005G025082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G025082PE.getD 4 dflt).a.lo = N3.frac (-367126990611) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G025082PE.getD 4 dflt).a.hi = q11EdgeS005G025082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G025082PE.getD 4 dflt).a.hi = N3.frac (-183563495305) (274877906944) := hBridge233.trans hBridge222
  have hInt235 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-6877934661514200000 : Int) * (-53517680665 : Int) * (141519729476644136056411652096 : Int) = (5751423607025809702545984375 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge239 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) = N3.frac (5751423607025809702545984375) (141519729476644136056411652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-6877934661514200000 : Int) * (-26758840333 : Int) * (70759864738322068028205826048 : Int) = (2875711803566638715816071875 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge244 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) = N3.frac (2875711803566638715816071875) (70759864738322068028205826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (90572626865052247076103457341440 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-1428394925540750098701 : Int) * (-183563495305 : Int) * (90572626865052247076103457341440 : Int) = (52440233041637061065815860019761 : Int) * 1647506485188428033800 * 274877906944 := by decide +kernel
  have hBridge249 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi) = N3.frac (52440233041637061065815860019761) (90572626865052247076103457341440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-1428394925540750098701 : Int) * (-367126990611 : Int) * (905726268650522470761034573414400 : Int) = (524402330417799005583699350296311 : Int) * 1647506485188428033800 * 549755813888 := by decide +kernel
  have hBridge254 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo) = N3.frac (524402330417799005583699350296311) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (90572626865052247076103457341440 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (90572626865052247076103457341440 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((5751423607025809702545984375 : Int) * 90572626865052247076103457341440 + (52440233041637061065815860019761 : Int) * 141519729476644136056411652096) * (90572626865052247076103457341440 : Int) = (56121144150133579275445290019761 : Int) * 141519729476644136056411652096 * 90572626865052247076103457341440 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)) = N3.frac (56121144150133579275445290019761) (90572626865052247076103457341440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((2875711803566638715816071875 : Int) * 905726268650522470761034573414400 + (524402330417799005583699350296311 : Int) * 70759864738322068028205826048) * (905726268650522470761034573414400 : Int) = (561211441503451981146145070296311 : Int) * 70759864738322068028205826048 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)) = N3.frac (561211441503451981146145070296311) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G025082P05.g.lo = N3.frac (66000832529) (549755813888) := by simp only [q11EdgeS005G025082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G025082P05.g.hi = N3.frac (132001665061) (1099511627776) := by simp only [q11EdgeS005G025082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G025082P05.l.lo = N3.frac (74725551663) (2199023255552) := by simp only [q11EdgeS005G025082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G025082P05.l.hi = N3.frac (74725551665) (2199023255552) := by simp only [q11EdgeS005G025082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G025082P05.a.lo = N3.frac (-209680181401) (274877906944) := by simp only [q11EdgeS005G025082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G025082P05.a.hi = N3.frac (-419360362801) (549755813888) := by simp only [q11EdgeS005G025082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G025082PE.getD 5 dflt).g.lo = q11EdgeS005G025082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G025082PE.getD 5 dflt).g.lo = N3.frac (66000832529) (549755813888) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G025082PE.getD 5 dflt).g.hi = q11EdgeS005G025082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G025082PE.getD 5 dflt).g.hi = N3.frac (132001665061) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G025082PE.getD 5 dflt).l.lo = q11EdgeS005G025082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G025082PE.getD 5 dflt).l.lo = N3.frac (74725551663) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G025082PE.getD 5 dflt).l.hi = q11EdgeS005G025082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G025082PE.getD 5 dflt).l.hi = N3.frac (74725551665) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G025082PE.getD 5 dflt).a.lo = q11EdgeS005G025082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G025082PE.getD 5 dflt).a.lo = N3.frac (-209680181401) (274877906944) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G025082PE.getD 5 dflt).a.hi = q11EdgeS005G025082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G025082PE.getD 5 dflt).a.hi = N3.frac (-419360362801) (549755813888) := hBridge281.trans hBridge270
  have hInt283 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-6877934661514200000 : Int) * (74725551665 : Int) * (283039458953288272112823304192 : Int) = (-8030585342148025612986609375 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) = N3.frac (-8030585342148025612986609375) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-6877934661514200000 : Int) * (74725551663 : Int) * (283039458953288272112823304192 : Int) = (-8030585341933090154814290625 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) = N3.frac (-8030585341933090154814290625) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-1428394925540750098701 : Int) * (-419360362801 : Int) * (905726268650522470761034573414400 : Int) = (599012214197876342500927918821501 : Int) * 1647506485188428033800 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi) = N3.frac (599012214197876342500927918821501) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-1428394925540750098701 : Int) * (-209680181401 : Int) * (452863134325261235380517286707200 : Int) = (299506107099652368713234334460101 : Int) * 1647506485188428033800 * 274877906944 := by decide +kernel
  have hBridge302 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo) = N3.frac (299506107099652368713234334460101) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-8030585342148025612986609375 : Int) * 905726268650522470761034573414400 + (599012214197876342500927918821501 : Int) * 283039458953288272112823304192) * (905726268650522470761034573414400 : Int) = (573314341103002660539370768821501 : Int) * 283039458953288272112823304192 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi)) = N3.frac (573314341103002660539370768821501) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-8030585341933090154814290625 : Int) * 452863134325261235380517286707200 + (299506107099652368713234334460101 : Int) * 283039458953288272112823304192) * (452863134325261235380517286707200 : Int) = (286657170552559424465531469460101 : Int) * 283039458953288272112823304192 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo)) = N3.frac (286657170552559424465531469460101) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G025082P06.g.lo = N3.frac (30398269195) (274877906944) := by simp only [q11EdgeS005G025082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G025082P06.g.hi = N3.frac (121593076785) (1099511627776) := by simp only [q11EdgeS005G025082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G025082P06.l.lo = N3.frac (258169127993) (2199023255552) := by simp only [q11EdgeS005G025082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G025082P06.l.hi = N3.frac (129084563999) (1099511627776) := by simp only [q11EdgeS005G025082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G025082P06.a.lo = N3.frac (-463582233269) (549755813888) := by simp only [q11EdgeS005G025082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G025082P06.a.hi = N3.frac (-115895558317) (137438953472) := by simp only [q11EdgeS005G025082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G025082PE.getD 6 dflt).g.lo = q11EdgeS005G025082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G025082PE.getD 6 dflt).g.lo = N3.frac (30398269195) (274877906944) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G025082PE.getD 6 dflt).g.hi = q11EdgeS005G025082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G025082PE.getD 6 dflt).g.hi = N3.frac (121593076785) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G025082PE.getD 6 dflt).l.lo = q11EdgeS005G025082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G025082PE.getD 6 dflt).l.lo = N3.frac (258169127993) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G025082PE.getD 6 dflt).l.hi = q11EdgeS005G025082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G025082PE.getD 6 dflt).l.hi = N3.frac (129084563999) (1099511627776) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G025082PE.getD 6 dflt).a.lo = q11EdgeS005G025082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G025082PE.getD 6 dflt).a.lo = N3.frac (-463582233269) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G025082PE.getD 6 dflt).a.hi = q11EdgeS005G025082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G025082PE.getD 6 dflt).a.hi = N3.frac (-115895558317) (137438953472) := hBridge329.trans hBridge318
  have hInt331 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-6877934661514200000 : Int) * (129084563999 : Int) * (141519729476644136056411652096 : Int) = (-13872424953049533627301340625 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge335 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) = N3.frac (-13872424953049533627301340625) (141519729476644136056411652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-6877934661514200000 : Int) * (258169127993 : Int) * (283039458953288272112823304192 : Int) = (-27744849905561728609171884375 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) = N3.frac (-27744849905561728609171884375) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-1428394925540750098701 : Int) * (-115895558317 : Int) * (226431567162630617690258643353600 : Int) = (165544627392714875823925251446217 : Int) * 1647506485188428033800 * 137438953472 := by decide +kernel
  have hBridge345 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi) = N3.frac (165544627392714875823925251446217) (226431567162630617690258643353600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-1428394925540750098701 : Int) * (-463582233269 : Int) * (905726268650522470761034573414400 : Int) = (662178509572287898221241755883569 : Int) * 1647506485188428033800 * 549755813888 := by decide +kernel
  have hBridge350 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo) = N3.frac (662178509572287898221241755883569) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-13872424953049533627301340625 : Int) * 226431567162630617690258643353600 + (165544627392714875823925251446217 : Int) * 141519729476644136056411652096) * (226431567162630617690258643353600 : Int) = (143348747467835622020243106446217 : Int) * 141519729476644136056411652096 * 226431567162630617690258643353600 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi)) = N3.frac (143348747467835622020243106446217) (226431567162630617690258643353600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-27744849905561728609171884375 : Int) * 905726268650522470761034573414400 + (662178509572287898221241755883569 : Int) * 283039458953288272112823304192) * (905726268650522470761034573414400 : Int) = (573394989874490366671891725883569 : Int) * 283039458953288272112823304192 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo)) = N3.frac (573394989874490366671891725883569) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G025082P07.g.lo = N3.frac (24948456049) (274877906944) := by simp only [q11EdgeS005G025082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G025082P07.g.hi = N3.frac (49896912115) (549755813888) := by simp only [q11EdgeS005G025082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G025082P07.l.lo = N3.frac (219319951927) (1099511627776) := by simp only [q11EdgeS005G025082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G025082P07.l.hi = N3.frac (438639903919) (2199023255552) := by simp only [q11EdgeS005G025082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G025082P07.a.lo = N3.frac (-1002095872603) (1099511627776) := by simp only [q11EdgeS005G025082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G025082P07.a.hi = N3.frac (-1002095872601) (1099511627776) := by simp only [q11EdgeS005G025082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G025082PE.getD 7 dflt).g.lo = q11EdgeS005G025082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G025082PE.getD 7 dflt).g.lo = N3.frac (24948456049) (274877906944) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G025082PE.getD 7 dflt).g.hi = q11EdgeS005G025082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G025082PE.getD 7 dflt).g.hi = N3.frac (49896912115) (549755813888) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G025082PE.getD 7 dflt).l.lo = q11EdgeS005G025082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G025082PE.getD 7 dflt).l.lo = N3.frac (219319951927) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G025082PE.getD 7 dflt).l.hi = q11EdgeS005G025082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G025082PE.getD 7 dflt).l.hi = N3.frac (438639903919) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G025082PE.getD 7 dflt).a.lo = q11EdgeS005G025082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G025082PE.getD 7 dflt).a.lo = N3.frac (-1002095872603) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G025082PE.getD 7 dflt).a.hi = q11EdgeS005G025082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G025082PE.getD 7 dflt).a.hi = N3.frac (-1002095872601) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-6877934661514200000 : Int) * (438639903919 : Int) * (283039458953288272112823304192 : Int) = (-47139634360746069922721090625 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) = N3.frac (-47139634360746069922721090625) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-6877934661514200000 : Int) * (219319951927 : Int) * (141519729476644136056411652096 : Int) = (-23569817176880333766060365625 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge388 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) = N3.frac (-23569817176880333766060365625) (141519729476644136056411652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-1428394925540750098701 : Int) * (-1002095872601 : Int) * (1811452537301044941522069146828800 : Int) = (1431388659328598391941855471591301 : Int) * 1647506485188428033800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi) = N3.frac (1431388659328598391941855471591301) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-1428394925540750098701 : Int) * (-1002095872603 : Int) * (1811452537301044941522069146828800 : Int) = (1431388659331455181792936971788703 : Int) * 1647506485188428033800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo) = N3.frac (1431388659331455181792936971788703) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-47139634360746069922721090625 : Int) * 1811452537301044941522069146828800 + (1431388659328598391941855471591301 : Int) * 283039458953288272112823304192) * (1811452537301044941522069146828800 : Int) = (1129694999419823544436440491591301 : Int) * 283039458953288272112823304192 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi)) = N3.frac (1129694999419823544436440491591301) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-23569817176880333766060365625 : Int) * 1811452537301044941522069146828800 + (1431388659331455181792936971788703 : Int) * 141519729476644136056411652096) * (1811452537301044941522069146828800 : Int) = (1129694999467386909587364291788703 : Int) * 141519729476644136056411652096 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo)) = N3.frac (1129694999467386909587364291788703) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G025082P08.g.lo = N3.frac (16720383085) (274877906944) := by simp only [q11EdgeS005G025082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G025082P08.g.hi = N3.frac (8360191543) (137438953472) := by simp only [q11EdgeS005G025082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G025082P08.l.lo = N3.frac (613468055065) (2199023255552) := by simp only [q11EdgeS005G025082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G025082P08.l.hi = N3.frac (613468055067) (2199023255552) := by simp only [q11EdgeS005G025082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G025082P08.a.lo = N3.frac (-532917155997) (549755813888) := by simp only [q11EdgeS005G025082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G025082P08.a.hi = N3.frac (-133229288999) (137438953472) := by simp only [q11EdgeS005G025082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G025082PE.getD 8 dflt).g.lo = q11EdgeS005G025082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G025082PE.getD 8 dflt).g.lo = N3.frac (16720383085) (274877906944) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G025082PE.getD 8 dflt).g.hi = q11EdgeS005G025082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G025082PE.getD 8 dflt).g.hi = N3.frac (8360191543) (137438953472) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G025082PE.getD 8 dflt).l.lo = q11EdgeS005G025082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G025082PE.getD 8 dflt).l.lo = N3.frac (613468055065) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G025082PE.getD 8 dflt).l.hi = q11EdgeS005G025082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G025082PE.getD 8 dflt).l.hi = N3.frac (613468055067) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G025082PE.getD 8 dflt).a.lo = q11EdgeS005G025082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G025082PE.getD 8 dflt).a.lo = N3.frac (-532917155997) (549755813888) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G025082PE.getD 8 dflt).a.hi = q11EdgeS005G025082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G025082PE.getD 8 dflt).a.hi = N3.frac (-133229288999) (137438953472) := hBridge425.trans hBridge414
  have hInt427 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-6877934661514200000 : Int) * (613468055067 : Int) * (283039458953288272112823304192 : Int) = (-65928018744953457050038303125 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) = N3.frac (-65928018744953457050038303125) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-6877934661514200000 : Int) * (613468055065 : Int) * (283039458953288272112823304192 : Int) = (-65928018744738521591865984375 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) = N3.frac (-65928018744738521591865984375) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-1428394925540750098701 : Int) * (-133229288999 : Int) * (226431567162630617690258643353600 : Int) = (190304040339573681251073303490299 : Int) * 1647506485188428033800 * 137438953472 := by decide +kernel
  have hBridge441 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi) = N3.frac (190304040339573681251073303490299) (226431567162630617690258643353600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-1428394925540750098701 : Int) * (-532917155997 : Int) * (905726268650522470761034573414400 : Int) = (761216161359723119929833964059897 : Int) * 1647506485188428033800 * 549755813888 := by decide +kernel
  have hBridge446 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo) = N3.frac (761216161359723119929833964059897) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-65928018744953457050038303125 : Int) * 226431567162630617690258643353600 + (190304040339573681251073303490299 : Int) * 283039458953288272112823304192) * (226431567162630617690258643353600 : Int) = (137561625343610915611042660990299 : Int) * 283039458953288272112823304192 * 226431567162630617690258643353600 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi)) = N3.frac (137561625343610915611042660990299) (226431567162630617690258643353600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-65928018744738521591865984375 : Int) * 905726268650522470761034573414400 + (761216161359723119929833964059897 : Int) * 283039458953288272112823304192) * (905726268650522470761034573414400 : Int) = (550246501376559850835862814059897 : Int) * 283039458953288272112823304192 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo)) = N3.frac (550246501376559850835862814059897) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G025082F00.g.lo = N3.frac (-132948714567) (1099511627776) := by simp only [q11EdgeS005G025082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G025082F00.g.hi = N3.frac (-33237178641) (274877906944) := by simp only [q11EdgeS005G025082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G025082F00.l.lo = N3.frac (-83698143) (34359738368) := by simp only [q11EdgeS005G025082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G025082F00.l.hi = N3.frac (-2678340575) (1099511627776) := by simp only [q11EdgeS005G025082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G025082F00.a.lo = N3.frac (49696360833) (68719476736) := by simp only [q11EdgeS005G025082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G025082F00.a.hi = N3.frac (397570886665) (549755813888) := by simp only [q11EdgeS005G025082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G025082FE.getD 0 dflt).g.lo = q11EdgeS005G025082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G025082FE.getD 0 dflt).g.lo = N3.frac (-132948714567) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G025082FE.getD 0 dflt).g.hi = q11EdgeS005G025082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G025082FE.getD 0 dflt).g.hi = N3.frac (-33237178641) (274877906944) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G025082FE.getD 0 dflt).l.lo = q11EdgeS005G025082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G025082FE.getD 0 dflt).l.lo = N3.frac (-83698143) (34359738368) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G025082FE.getD 0 dflt).l.hi = q11EdgeS005G025082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G025082FE.getD 0 dflt).l.hi = N3.frac (-2678340575) (1099511627776) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G025082FE.getD 0 dflt).a.lo = q11EdgeS005G025082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G025082FE.getD 0 dflt).a.lo = N3.frac (49696360833) (68719476736) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G025082FE.getD 0 dflt).a.hi = q11EdgeS005G025082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G025082FE.getD 0 dflt).a.hi = N3.frac (397570886665) (549755813888) := hBridge473.trans hBridge462
  have hInt475 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-6877934661514200000 : Int) * (-2678340575 : Int) * (141519729476644136056411652096 : Int) = (287835179314568324979140625 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge479 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) = N3.frac (287835179314568324979140625) (141519729476644136056411652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (4422491546145129251762864128 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-6877934661514200000 : Int) * (-83698143 : Int) * (4422491546145129251762864128 : Int) = (8994849356938626689540625 : Int) * 8237532425942140169 * 34359738368 := by decide +kernel
  have hBridge484 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) = N3.frac (8994849356938626689540625) (4422491546145129251762864128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-1428394925540750098701 : Int) * (397570886665 : Int) * (181145253730104494152206914682880 : Int) = (-113577647411004534265948566944433 : Int) * 1647506485188428033800 * 549755813888 := by decide +kernel
  have hBridge489 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi) = N3.frac (-113577647411004534265948566944433) (181145253730104494152206914682880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (113215783581315308845129321676800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-1428394925540750098701 : Int) * (49696360833 : Int) * (113215783581315308845129321676800 : Int) = (-70986029631699284550525260577933 : Int) * 1647506485188428033800 * 68719476736 := by decide +kernel
  have hBridge494 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo) = N3.frac (-70986029631699284550525260577933) (113215783581315308845129321676800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((287835179314568324979140625 : Int) * 181145253730104494152206914682880 + (-113577647411004534265948566944433 : Int) * 141519729476644136056411652096) * (181145253730104494152206914682880 : Int) = (-113209218381481886809975266944433 : Int) * 141519729476644136056411652096 * 181145253730104494152206914682880 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi)) = N3.frac (-113209218381481886809975266944433) (181145253730104494152206914682880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (4422491546145129251762864128 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (113215783581315308845129321676800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (113215783581315308845129321676800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((8994849356938626689540625 : Int) * 113215783581315308845129321676800 + (-70986029631699284550525260577933 : Int) * 4422491546145129251762864128) * (113215783581315308845129321676800 : Int) = (-70755761488161655707273020577933 : Int) * 4422491546145129251762864128 * 113215783581315308845129321676800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo)) = N3.frac (-70755761488161655707273020577933) (113215783581315308845129321676800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G025082F01.g.lo = N3.frac (53049683071) (274877906944) := by simp only [q11EdgeS005G025082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G025082F01.g.hi = N3.frac (414450649) (2147483648) := by simp only [q11EdgeS005G025082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G025082F01.l.lo = N3.frac (1317870600137) (2199023255552) := by simp only [q11EdgeS005G025082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G025082F01.l.hi = N3.frac (1317870600139) (2199023255552) := by simp only [q11EdgeS005G025082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G025082F01.a.lo = N3.frac (630864732787) (549755813888) := by simp only [q11EdgeS005G025082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G025082F01.a.hi = N3.frac (157716183197) (137438953472) := by simp only [q11EdgeS005G025082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G025082FE.getD 1 dflt).g.lo = q11EdgeS005G025082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G025082FE.getD 1 dflt).g.lo = N3.frac (53049683071) (274877906944) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G025082FE.getD 1 dflt).g.hi = q11EdgeS005G025082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G025082FE.getD 1 dflt).g.hi = N3.frac (414450649) (2147483648) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G025082FE.getD 1 dflt).l.lo = q11EdgeS005G025082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G025082FE.getD 1 dflt).l.lo = N3.frac (1317870600137) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G025082FE.getD 1 dflt).l.hi = q11EdgeS005G025082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G025082FE.getD 1 dflt).l.hi = N3.frac (1317870600139) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G025082FE.getD 1 dflt).a.lo = q11EdgeS005G025082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G025082FE.getD 1 dflt).a.lo = N3.frac (630864732787) (549755813888) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G025082FE.getD 1 dflt).a.hi = q11EdgeS005G025082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G025082FE.getD 1 dflt).a.hi = N3.frac (157716183197) (137438953472) := hBridge521.trans hBridge510
  have hInt523 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-6877934661514200000 : Int) * (1317870600139 : Int) * (283039458953288272112823304192 : Int) = (-141628560626352321569851153125 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) = N3.frac (-141628560626352321569851153125) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-6877934661514200000 : Int) * (1317870600137 : Int) * (283039458953288272112823304192 : Int) = (-141628560626137386111678834375 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) = N3.frac (-141628560626137386111678834375) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-1428394925540750098701 : Int) * (157716183197 : Int) * (226431567162630617690258643353600 : Int) = (-225280995754250116855522747727097 : Int) * 1647506485188428033800 * 137438953472 := by decide +kernel
  have hBridge537 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi) = N3.frac (-225280995754250116855522747727097) (226431567162630617690258643353600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-1428394925540750098701 : Int) * (630864732787 : Int) * (905726268650522470761034573414400 : Int) = (-901123983015572072496550240809687 : Int) * 1647506485188428033800 * 549755813888 := by decide +kernel
  have hBridge542 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo) = N3.frac (-901123983015572072496550240809687) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-141628560626352321569851153125 : Int) * 226431567162630617690258643353600 + (-225280995754250116855522747727097 : Int) * 283039458953288272112823304192) * (226431567162630617690258643353600 : Int) = (-338583844255331974111403670227097 : Int) * 283039458953288272112823304192 * 226431567162630617690258643353600 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi)) = N3.frac (-338583844255331974111403670227097) (226431567162630617690258643353600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-141628560626137386111678834375 : Int) * 905726268650522470761034573414400 + (-901123983015572072496550240809687 : Int) * 283039458953288272112823304192) * (905726268650522470761034573414400 : Int) = (-1354335377019211708053922510809687 : Int) * 283039458953288272112823304192 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo)) = N3.frac (-1354335377019211708053922510809687) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G025082F02.g.lo = N3.frac (278585436975) (274877906944) := by simp only [q11EdgeS005G025082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G025082F02.g.hi = N3.frac (1114341747905) (1099511627776) := by simp only [q11EdgeS005G025082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G025082F02.l.lo = N3.frac (558784193985) (549755813888) := by simp only [q11EdgeS005G025082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G025082F02.l.hi = N3.frac (1117568387971) (1099511627776) := by simp only [q11EdgeS005G025082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G025082F02.a.lo = N3.frac (356442121643) (274877906944) := by simp only [q11EdgeS005G025082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G025082F02.a.hi = N3.frac (712884243287) (549755813888) := by simp only [q11EdgeS005G025082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G025082FE.getD 2 dflt).g.lo = q11EdgeS005G025082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G025082FE.getD 2 dflt).g.lo = N3.frac (278585436975) (274877906944) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G025082FE.getD 2 dflt).g.hi = q11EdgeS005G025082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G025082FE.getD 2 dflt).g.hi = N3.frac (1114341747905) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G025082FE.getD 2 dflt).l.lo = q11EdgeS005G025082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G025082FE.getD 2 dflt).l.lo = N3.frac (558784193985) (549755813888) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G025082FE.getD 2 dflt).l.hi = q11EdgeS005G025082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G025082FE.getD 2 dflt).l.hi = N3.frac (1117568387971) (1099511627776) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G025082FE.getD 2 dflt).a.lo = q11EdgeS005G025082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G025082FE.getD 2 dflt).a.lo = N3.frac (356442121643) (274877906944) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G025082FE.getD 2 dflt).a.hi = q11EdgeS005G025082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G025082FE.getD 2 dflt).a.hi = N3.frac (712884243287) (549755813888) := hBridge569.trans hBridge558
  have hInt571 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-6877934661514200000 : Int) * (1117568387971 : Int) * (141519729476644136056411652096 : Int) = (-120102536753723281686338878125 : Int) * 8237532425942140169 * 1099511627776 := by decide +kernel
  have hBridge575 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) = N3.frac (-120102536753723281686338878125) (141519729476644136056411652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-6877934661514200000 : Int) * (558784193985 : Int) * (70759864738322068028205826048 : Int) = (-60051268376807906978626359375 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge580 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) = N3.frac (-60051268376807906978626359375) (70759864738322068028205826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-1428394925540750098701 : Int) * (712884243287 : Int) * (905726268650522470761034573414400 : Int) = (-1018280235609108343394832946670187 : Int) * 1647506485188428033800 * 549755813888 := by decide +kernel
  have hBridge585 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi) = N3.frac (-1018280235609108343394832946670187) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-1428394925540750098701 : Int) * (356442121643 : Int) * (452863134325261235380517286707200 : Int) = (-509140117803839974234646098285743 : Int) * 1647506485188428033800 * 274877906944 := by decide +kernel
  have hBridge590 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo) = N3.frac (-509140117803839974234646098285743) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (141519729476644136056411652096 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-120102536753723281686338878125 : Int) * 905726268650522470761034573414400 + (-1018280235609108343394832946670187 : Int) * 141519729476644136056411652096) * (905726268650522470761034573414400 : Int) = (-1786936470832937346187401766670187 : Int) * 141519729476644136056411652096 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi)) = N3.frac (-1786936470832937346187401766670187) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (70759864738322068028205826048 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-60051268376807906978626359375 : Int) * 452863134325261235380517286707200 + (-509140117803839974234646098285743 : Int) * 70759864738322068028205826048) * (452863134325261235380517286707200 : Int) = (-893468235415410578897854798285743 : Int) * 70759864738322068028205826048 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo)) = N3.frac (-893468235415410578897854798285743) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G025082F03.g.lo = N3.frac (2405522140055) (1099511627776) := by simp only [q11EdgeS005G025082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G025082F03.g.hi = N3.frac (2405522140061) (1099511627776) := by simp only [q11EdgeS005G025082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G025082F03.l.lo = N3.frac (2898221014745) (2199023255552) := by simp only [q11EdgeS005G025082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G025082F03.l.hi = N3.frac (2898221014747) (2199023255552) := by simp only [q11EdgeS005G025082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G025082F03.a.lo = N3.frac (376373868471) (274877906944) := by simp only [q11EdgeS005G025082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G025082F03.a.hi = N3.frac (752747736943) (549755813888) := by simp only [q11EdgeS005G025082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G025082FE.getD 3 dflt).g.lo = q11EdgeS005G025082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G025082FE.getD 3 dflt).g.lo = N3.frac (2405522140055) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G025082FE.getD 3 dflt).g.hi = q11EdgeS005G025082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G025082FE.getD 3 dflt).g.hi = N3.frac (2405522140061) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G025082FE.getD 3 dflt).l.lo = q11EdgeS005G025082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G025082FE.getD 3 dflt).l.lo = N3.frac (2898221014745) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G025082FE.getD 3 dflt).l.hi = q11EdgeS005G025082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G025082FE.getD 3 dflt).l.hi = N3.frac (2898221014747) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G025082FE.getD 3 dflt).a.lo = q11EdgeS005G025082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G025082FE.getD 3 dflt).a.lo = N3.frac (376373868471) (274877906944) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G025082FE.getD 3 dflt).a.hi = q11EdgeS005G025082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G025082FE.getD 3 dflt).a.hi = N3.frac (752747736943) (549755813888) := hBridge617.trans hBridge606
  have hInt619 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-6877934661514200000 : Int) * (2898221014747 : Int) * (283039458953288272112823304192 : Int) = (-311465230844644510805467303125 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) = N3.frac (-311465230844644510805467303125) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-6877934661514200000 : Int) * (2898221014745 : Int) * (283039458953288272112823304192 : Int) = (-311465230844429575347294984375 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) = N3.frac (-311465230844429575347294984375) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-1428394925540750098701 : Int) * (752747736943 : Int) * (905726268650522470761034573414400 : Int) = (-1075221047661664627323881634011043 : Int) * 1647506485188428033800 * 549755813888 := by decide +kernel
  have hBridge633 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi) = N3.frac (-1075221047661664627323881634011043) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-1428394925540750098701 : Int) * (376373868471 : Int) * (452863134325261235380517286707200 : Int) = (-537610523830118116199170441956171 : Int) * 1647506485188428033800 * 274877906944 := by decide +kernel
  have hBridge638 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo) = N3.frac (-537610523830118116199170441956171) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-311465230844644510805467303125 : Int) * 905726268650522470761034573414400 + (-1075221047661664627323881634011043 : Int) * 283039458953288272112823304192) * (905726268650522470761034573414400 : Int) = (-2071909786364527061901377004011043 : Int) * 283039458953288272112823304192 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi)) = N3.frac (-2071909786364527061901377004011043) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-311465230844429575347294984375 : Int) * 452863134325261235380517286707200 + (-537610523830118116199170441956171 : Int) * 283039458953288272112823304192) * (452863134325261235380517286707200 : Int) = (-1035954893181205436754842416956171 : Int) * 283039458953288272112823304192 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo)) = N3.frac (-1035954893181205436754842416956171) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G025082F04.g.lo = N3.frac (3988009013519) (1099511627776) := by simp only [q11EdgeS005G025082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G025082F04.g.hi = N3.frac (249250563475) (68719476736) := by simp only [q11EdgeS005G025082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G025082F04.l.lo = N3.frac (3412365886033) (2199023255552) := by simp only [q11EdgeS005G025082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G025082F04.l.hi = N3.frac (3412365886925) (2199023255552) := by simp only [q11EdgeS005G025082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G025082F04.a.lo = N3.frac (388036566443) (274877906944) := by simp only [q11EdgeS005G025082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G025082F04.a.hi = N3.frac (776073132887) (549755813888) := by simp only [q11EdgeS005G025082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G025082FE.getD 4 dflt).g.lo = q11EdgeS005G025082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G025082FE.getD 4 dflt).g.lo = N3.frac (3988009013519) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G025082FE.getD 4 dflt).g.hi = q11EdgeS005G025082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G025082FE.getD 4 dflt).g.hi = N3.frac (249250563475) (68719476736) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G025082FE.getD 4 dflt).l.lo = q11EdgeS005G025082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G025082FE.getD 4 dflt).l.lo = N3.frac (3412365886033) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G025082FE.getD 4 dflt).l.hi = q11EdgeS005G025082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G025082FE.getD 4 dflt).l.hi = N3.frac (3412365886925) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G025082FE.getD 4 dflt).a.lo = q11EdgeS005G025082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G025082FE.getD 4 dflt).a.lo = N3.frac (388036566443) (274877906944) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G025082FE.getD 4 dflt).a.hi = q11EdgeS005G025082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G025082FE.getD 4 dflt).a.hi = N3.frac (776073132887) (549755813888) := hBridge665.trans hBridge654
  have hInt667 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-6877934661514200000 : Int) * (3412365886925 : Int) * (283039458953288272112823304192 : Int) = (-366719212678907855413778671875 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.hi) = N3.frac (-366719212678907855413778671875) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-6877934661514200000 : Int) * (3412365886033 : Int) * (283039458953288272112823304192 : Int) = (-366719212583046641068924509375 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.lo) = N3.frac (-366719212583046641068924509375) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-1428394925540750098701 : Int) * (776073132887 : Int) * (905726268650522470761034573414400 : Int) = (-1108538924864303021682839539079787 : Int) * 1647506485188428033800 * 549755813888 := by decide +kernel
  have hBridge681 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.hi) = N3.frac (-1108538924864303021682839539079787) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-1428394925540750098701 : Int) * (388036566443 : Int) * (452863134325261235380517286707200 : Int) = (-554269462431437313378649394490543 : Int) * 1647506485188428033800 * 274877906944 := by decide +kernel
  have hBridge686 : (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.lo) = N3.frac (-554269462431437313378649394490543) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-366719212678907855413778671875 : Int) * 905726268650522470761034573414400 + (-1108538924864303021682839539079787 : Int) * 283039458953288272112823304192) * (905726268650522470761034573414400 : Int) = (-2282040405436808159006931289079787 : Int) * 283039458953288272112823304192 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.hi)) = N3.frac (-2282040405436808159006931289079787) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-366719212583046641068924509375 : Int) * 452863134325261235380517286707200 + (-554269462431437313378649394490543 : Int) * 283039458953288272112823304192) * (452863134325261235380517286707200 : Int) = (-1141020202564311939088928609490543 : Int) * 283039458953288272112823304192 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.lo)) = N3.frac (-1141020202564311939088928609490543) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G025082E0.g.lo = N3.frac (-49830074581) (1099511627776) := by simp only [q11EdgeS005G025082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G025082E0.g.hi = N3.frac (-49830074579) (1099511627776) := by simp only [q11EdgeS005G025082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G025082E0.l.lo = N3.frac (-589533446141) (2199023255552) := by simp only [q11EdgeS005G025082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G025082E0.l.hi = N3.frac (-589533446139) (2199023255552) := by simp only [q11EdgeS005G025082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G025082E0.a.lo = N3.frac (231958037095) (1099511627776) := by simp only [q11EdgeS005G025082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G025082E0.a.hi = N3.frac (231958037097) (1099511627776) := by simp only [q11EdgeS005G025082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-6877934661514200000 : Int) * (-589533446139 : Int) * (283039458953288272112823304192 : Int) = (63355820676895981591932403125 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) = N3.frac (63355820676895981591932403125) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-6877934661514200000 : Int) * (-589533446141 : Int) * (283039458953288272112823304192 : Int) = (63355820677110917050104721875 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) = N3.frac (63355820677110917050104721875) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-1428394925540750098701 : Int) * (231958037097 : Int) * (1811452537301044941522069146828800 : Int) = (-331327683127747864179692969510997 : Int) * 1647506485188428033800 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi) = N3.frac (-331327683127747864179692969510997) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (362290507460208988304413829365760 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-1428394925540750098701 : Int) * (231958037095 : Int) * (362290507460208988304413829365760 : Int) = (-66265536624978214865722293862719 : Int) * 1647506485188428033800 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo) = N3.frac (-66265536624978214865722293862719) (362290507460208988304413829365760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((63355820676895981591932403125 : Int) * 1811452537301044941522069146828800 + (-331327683127747864179692969510997 : Int) * 283039458953288272112823304192) * (1811452537301044941522069146828800 : Int) = (74149569204386418008674410489003 : Int) * 283039458953288272112823304192 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)) = N3.frac (74149569204386418008674410489003) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (362290507460208988304413829365760 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (362290507460208988304413829365760 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((63355820677110917050104721875 : Int) * 362290507460208988304413829365760 + (-66265536624978214865722293862719 : Int) * 283039458953288272112823304192) * (362290507460208988304413829365760 : Int) = (14829913841723758958411750137281 : Int) * 283039458953288272112823304192 * 362290507460208988304413829365760 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)) = N3.frac (14829913841723758958411750137281) (362290507460208988304413829365760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G025082E2.g.lo = N3.frac (-169638037017) (549755813888) := by simp only [q11EdgeS005G025082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G025082E2.g.hi = N3.frac (-339276074029) (1099511627776) := by simp only [q11EdgeS005G025082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G025082E2.l.lo = N3.frac (1508839708143) (2199023255552) := by simp only [q11EdgeS005G025082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G025082E2.l.hi = N3.frac (1508839708145) (2199023255552) := by simp only [q11EdgeS005G025082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G025082E2.a.lo = N3.frac (-651298311375) (549755813888) := by simp only [q11EdgeS005G025082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G025082E2.a.hi = N3.frac (-325649155687) (274877906944) := by simp only [q11EdgeS005G025082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-6877934661514200000 : Int) * (1508839708145 : Int) * (283039458953288272112823304192 : Int) = (-162151576989366638933955609375 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.hi) = N3.frac (-162151576989366638933955609375) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-6877934661514200000 : Int) * (1508839708143 : Int) * (283039458953288272112823304192 : Int) = (-162151576989151703475783290625 : Int) * 8237532425942140169 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.lo) = N3.frac (-162151576989151703475783290625) (283039458953288272112823304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-1428394925540750098701 : Int) * (-325649155687 : Int) * (452863134325261235380517286707200 : Int) = (465155601489940501554642565462587 : Int) * 1647506485188428033800 * 274877906944 := by decide +kernel
  have hBridge753 : (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.hi) = N3.frac (465155601489940501554642565462587) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (36229050746020898830441382936576 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-1428394925540750098701 : Int) * (-651298311375 : Int) * (36229050746020898830441382936576 : Int) = (37212448119252375921393035240955 : Int) * 1647506485188428033800 * 549755813888 := by decide +kernel
  have hBridge758 : (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.lo) = N3.frac (37212448119252375921393035240955) (36229050746020898830441382936576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-162151576989366638933955609375 : Int) * 452863134325261235380517286707200 + (465155601489940501554642565462587 : Int) * 283039458953288272112823304192) * (452863134325261235380517286707200 : Int) = (205713078306953879260313590462587 : Int) * 283039458953288272112823304192 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.hi)) = N3.frac (205713078306953879260313590462587) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (283039458953288272112823304192 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (36229050746020898830441382936576 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (36229050746020898830441382936576 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-162151576989151703475783290625 : Int) * 36229050746020898830441382936576 + (37212448119252375921393035240955 : Int) * 283039458953288272112823304192) * (36229050746020898830441382936576 : Int) = (16457046264640957876492774040955 : Int) * 283039458953288272112823304192 * 36229050746020898830441382936576 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.lo)) = N3.frac (16457046264640957876492774040955) (36229050746020898830441382936576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((616314732557645717507296535890137 : Int) * 905726268650522470761034573414400 - (409376402883897829887623702781819 : Int) * 1811452537301044941522069146828800) * (1811452537301044941522069146828800 : Int) = (-202438073210149942267950869673501 : Int) * 1811452537301044941522069146828800 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))) = N3.frac (-202438073210149942267950869673501) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((616314732561878094290680876087539 : Int) * 452863134325261235380517286707200 - (204688201440890820747965766341559 : Int) * 1811452537301044941522069146828800) * (1811452537301044941522069146828800 : Int) = (-202438073201685188701182189278697 : Int) * 1811452537301044941522069146828800 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))) = N3.frac (-202438073201685188701182189278697) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-202438073210149942267950869673501 : Int) * (56607891790657654422564660838400000000000000 : Int) = (-472355504157016531958552029238169 : Int) * 93750000000 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)))) = N3.frac (-472355504157016531958552029238169) (56607891790657654422564660838400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-202438073201685188701182189278697 : Int) * (56607891790657654422564660838400000000000000 : Int) = (-472355504137265440302758441650293 : Int) * 93750000000 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)))) = N3.frac (-472355504137265440302758441650293) (56607891790657654422564660838400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 56607891790657654422564660838400000000000000 + (-472355504157016531958552029238169 : Int) * 1) * (56607891790657654422564660838400000000000000 : Int) = (-472355504157016531958552029238169 : Int) * 1 * 56607891790657654422564660838400000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) = N3.frac (-472355504157016531958552029238169) (56607891790657654422564660838400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 56607891790657654422564660838400000000000000 + (-472355504137265440302758441650293 : Int) * 1) * (56607891790657654422564660838400000000000000 : Int) = (-472355504137265440302758441650293 : Int) * 1 * 56607891790657654422564660838400000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) = N3.frac (-472355504137265440302758441650293) (56607891790657654422564660838400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((204688201440890820747965766341559 : Int) * 452863134325261235380517286707200 - (241820837030828514129121570046193 : Int) * 452863134325261235380517286707200) * (226431567162630617690258643353600 : Int) = (-18566317794968846690577901852317 : Int) * 452863134325261235380517286707200 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))) = N3.frac (-18566317794968846690577901852317) (226431567162630617690258643353600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((409376402883897829887623702781819 : Int) * 181145253730104494152206914682880 - (96728334636727172144543519998737 : Int) * 905726268650522470761034573414400) * (452863134325261235380517286707200 : Int) = (-37132635149869015417546948605933 : Int) * 905726268650522470761034573414400 * 181145253730104494152206914682880 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))) = N3.frac (-37132635149869015417546948605933) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-18566317794968846690577901852317 : Int) * (1 : Int) = (0 : Int) * 1 * 226431567162630617690258643353600 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-37132635149869015417546948605933 : Int) * (1 : Int) = (0 : Int) * 1 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-472355504157016531958552029238169 : Int) * 1 + (0 : Int) * 56607891790657654422564660838400000000000000) * (56607891790657654422564660838400000000000000 : Int) = (-472355504157016531958552029238169 : Int) * 56607891790657654422564660838400000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))))) = N3.frac (-472355504157016531958552029238169) (56607891790657654422564660838400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-472355504137265440302758441650293 : Int) * 1 + (0 : Int) * 56607891790657654422564660838400000000000000) * (56607891790657654422564660838400000000000000 : Int) = (-472355504137265440302758441650293 : Int) * 56607891790657654422564660838400000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))))) = N3.frac (-472355504137265440302758441650293) (56607891790657654422564660838400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((96728334636727172144543519998737 : Int) * 1811452537301044941522069146828800 - (1065752198630360665717177268173941 : Int) * 181145253730104494152206914682880) * (1811452537301044941522069146828800 : Int) = (-98468852263088944271742068186571 : Int) * 181145253730104494152206914682880 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo))) = N3.frac (-98468852263088944271742068186571) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((241820837030828514129121570046193 : Int) * 1811452537301044941522069146828800 - (1065752198619250354272278727976539 : Int) * 452863134325261235380517286707200) * (1811452537301044941522069146828800 : Int) = (-98468850495936297755792447791767 : Int) * 452863134325261235380517286707200 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi))) = N3.frac (-98468850495936297755792447791767) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (9057262686505224707610345734144000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-98468852263088944271742068186571 : Int) * (9057262686505224707610345734144000000000000 : Int) = (-141404759386782227304086845052572965242821 : Int) * 15000000000 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)))) = N3.frac (-141404759386782227304086845052572965242821) (9057262686505224707610345734144000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (9057262686505224707610345734144000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-98468850495936297755792447791767 : Int) * (9057262686505224707610345734144000000000000 : Int) = (-141404756849088438483799770433962484873017 : Int) * 15000000000 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)))) = N3.frac (-141404756849088438483799770433962484873017) (9057262686505224707610345734144000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (9057262686505224707610345734144000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (226431567162630617690258643353600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-472355504157016531958552029238169 : Int) * 9057262686505224707610345734144000000000000 + (-141404759386782227304086845052572965242821 : Int) * 56607891790657654422564660838400000000000000) * (226431567162630617690258643353600000000000000 : Int) = (-3535118986558977699230237254148532248023201 : Int) * 56607891790657654422564660838400000000000000 * 9057262686505224707610345734144000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo))))) = N3.frac (-3535118986558977699230237254148532248023201) (226431567162630617690258643353600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (9057262686505224707610345734144000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (226431567162630617690258643353600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-472355504137265440302758441650293 : Int) * 9057262686505224707610345734144000000000000 + (-141404756849088438483799770433962484873017 : Int) * 56607891790657654422564660838400000000000000) * (226431567162630617690258643353600000000000000 : Int) = (-3535118923116632978644056022060095888426597 : Int) * 56607891790657654422564660838400000000000000 * 9057262686505224707610345734144000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi))))) = N3.frac (-3535118923116632978644056022060095888426597) (226431567162630617690258643353600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((1065752198619250354272278727976539 : Int) * 905726268650522470761034573414400 - (561211441503451981146145070296311 : Int) * 1811452537301044941522069146828800) * (1811452537301044941522069146828800 : Int) = (-56670684387653608020011412616083 : Int) * 1811452537301044941522069146828800 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo))) = N3.frac (-56670684387653608020011412616083) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (90572626865052247076103457341440 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((1065752198630360665717177268173941 : Int) * 90572626865052247076103457341440 - (56121144150133579275445290019761 : Int) * 1811452537301044941522069146828800) * (1811452537301044941522069146828800 : Int) = (-56670684372310919791728532221279 : Int) * 1811452537301044941522069146828800 * 90572626865052247076103457341440 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi))) = N3.frac (-56670684372310919791728532221279) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (226431567162630617690258643353600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-56670684387653608020011412616083 : Int) * (226431567162630617690258643353600000000000000 : Int) = (-3909127460115716658901791679824975922009969 : Int) * 375000000000 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)))) = N3.frac (-3909127460115716658901791679824975922009969) (226431567162630617690258643353600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (226431567162630617690258643353600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-56670684372310919791728532221279 : Int) * (226431567162630617690258643353600000000000000 : Int) = (-3909127459057382451132079796928988725814197 : Int) * 375000000000 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)))) = N3.frac (-3909127459057382451132079796928988725814197) (226431567162630617690258643353600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (226431567162630617690258643353600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (226431567162630617690258643353600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (22643156716263061769025864335360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-3535118986558977699230237254148532248023201 : Int) * 226431567162630617690258643353600000000000000 + (-3909127460115716658901791679824975922009969 : Int) * 226431567162630617690258643353600000000000000) * (22643156716263061769025864335360000000000000 : Int) = (-744424644667469435813202893397350817003317 : Int) * 226431567162630617690258643353600000000000000 * 226431567162630617690258643353600000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo))))) = N3.frac (-744424644667469435813202893397350817003317) (22643156716263061769025864335360000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (226431567162630617690258643353600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (226431567162630617690258643353600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-3535118923116632978644056022060095888426597 : Int) * 226431567162630617690258643353600000000000000 + (-3909127459057382451132079796928988725814197 : Int) * 226431567162630617690258643353600000000000000) * (113215783581315308845129321676800000000000000 : Int) = (-3722123191087007714888067909494542307120397 : Int) * 226431567162630617690258643353600000000000000 * 226431567162630617690258643353600000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi))))) = N3.frac (-3722123191087007714888067909494542307120397) (113215783581315308845129321676800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (90572626865052247076103457341440 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (28303945895328827211282330419200 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((56121144150133579275445290019761 : Int) * 452863134325261235380517286707200 - (286657170552559424465531469460101 : Int) * 90572626865052247076103457341440) * (28303945895328827211282330419200 : Int) = (-378215612618220505519063710081 : Int) * 90572626865052247076103457341440 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo))) = N3.frac (-378215612618220505519063710081) (28303945895328827211282330419200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (90572626865052247076103457341440 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((561211441503451981146145070296311 : Int) * 905726268650522470761034573414400 - (573314341103002660539370768821501 : Int) * 905726268650522470761034573414400) * (90572626865052247076103457341440 : Int) = (-1210289959955067939322569852519 : Int) * 905726268650522470761034573414400 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi))) = N3.frac (-1210289959955067939322569852519) (90572626865052247076103457341440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (28303945895328827211282330419200 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (70759864738322068028205826048000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-378215612618220505519063710081 : Int) * (70759864738322068028205826048000000000000 : Int) = (-657727519830523817015158859078946353599 : Int) * 7500000000 * 28303945895328827211282330419200 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo)))) = N3.frac (-657727519830523817015158859078946353599) (70759864738322068028205826048000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (90572626865052247076103457341440 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (226431567162630617690258643353600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-1210289959955067939322569852519 : Int) * (226431567162630617690258643353600000000000 : Int) = (-2104728062721654064158891968960116211801 : Int) * 7500000000 * 90572626865052247076103457341440 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi)))) = N3.frac (-2104728062721654064158891968960116211801) (226431567162630617690258643353600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (22643156716263061769025864335360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (70759864738322068028205826048000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (22643156716263061769025864335360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-744424644667469435813202893397350817003317 : Int) * 70759864738322068028205826048000000000000 + (-657727519830523817015158859078946353599 : Int) * 22643156716263061769025864335360000000000000) * (22643156716263061769025864335360000000000000 : Int) = (-954897451013237057258053728302613650154997 : Int) * 22643156716263061769025864335360000000000000 * 70759864738322068028205826048000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo))))) = N3.frac (-954897451013237057258053728302613650154997) (22643156716263061769025864335360000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (226431567162630617690258643353600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-3722123191087007714888067909494542307120397 : Int) * 226431567162630617690258643353600000000000 + (-2104728062721654064158891968960116211801 : Int) * 113215783581315308845129321676800000000000000) * (113215783581315308845129321676800000000000000 : Int) = (-4774487222447834746967513893974600413020897 : Int) * 113215783581315308845129321676800000000000000 * 226431567162630617690258643353600000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi))))) = N3.frac (-4774487222447834746967513893974600413020897) (113215783581315308845129321676800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((573314341103002660539370768821501 : Int) * 905726268650522470761034573414400 - (573394989874490366671891725883569 : Int) * 905726268650522470761034573414400) * (226431567162630617690258643353600 : Int) = (-20162192871926533130239265517 : Int) * 905726268650522470761034573414400 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo))) = N3.frac (-20162192871926533130239265517) (226431567162630617690258643353600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((286657170552559424465531469460101 : Int) * 226431567162630617690258643353600 - (143348747467835622020243106446217 : Int) * 452863134325261235380517286707200) * (452863134325261235380517286707200 : Int) = (-40324383111819574954743432333 : Int) * 452863134325261235380517286707200 * 226431567162630617690258643353600 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi))) = N3.frac (-40324383111819574954743432333) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (7075986473832206802820582604800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-20162192871926533130239265517 : Int) * (7075986473832206802820582604800000000000000 : Int) = (-540445574002142623542591229055405135509 : Int) * 93750000000 * 226431567162630617690258643353600 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo)))) = N3.frac (-540445574002142623542591229055405135509) (7075986473832206802820582604800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (14151972947664413605641165209600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-40324383111819574954743432333 : Int) * (14151972947664413605641165209600000000000000 : Int) = (-1080891077452889372769658647913563333941 : Int) * 93750000000 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi)))) = N3.frac (-1080891077452889372769658647913563333941) (14151972947664413605641165209600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (22643156716263061769025864335360000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (7075986473832206802820582604800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-954897451013237057258053728302613650154997 : Int) * 7075986473832206802820582604800000000000000 + (-540445574002142623542591229055405135509 : Int) * 22643156716263061769025864335360000000000000) * (113215783581315308845129321676800000000000000 : Int) = (-4783134384250219568266950101177954732943129 : Int) * 22643156716263061769025864335360000000000000 * 7075986473832206802820582604800000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo))))) = N3.frac (-4783134384250219568266950101177954732943129) (113215783581315308845129321676800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (14151972947664413605641165209600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (4528631343252612353805172867072000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-4774487222447834746967513893974600413020897 : Int) * 14151972947664413605641165209600000000000000 + (-1080891077452889372769658647913563333941 : Int) * 113215783581315308845129321676800000000000000) * (4528631343252612353805172867072000000000000 : Int) = (-191325374042698314477986846526316356787697 : Int) * 113215783581315308845129321676800000000000000 * 14151972947664413605641165209600000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi))))) = N3.frac (-191325374042698314477986846526316356787697) (4528631343252612353805172867072000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((143348747467835622020243106446217 : Int) * 1811452537301044941522069146828800 - (1129694999467386909587364291788703 : Int) * 226431567162630617690258643353600) * (1811452537301044941522069146828800 : Int) = (17094980275298066574580559781033 : Int) * 226431567162630617690258643353600 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo))) = N3.frac (17094980275298066574580559781033) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((573394989874490366671891725883569 : Int) * 1811452537301044941522069146828800 - (1129694999419823544436440491591301 : Int) * 905726268650522470761034573414400) * (1811452537301044941522069146828800 : Int) = (17094980329157188907342960175837 : Int) * 905726268650522470761034573414400 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi))) = N3.frac (17094980329157188907342960175837) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (17094980275298066574580559781033 : Int) * (56607891790657654422564660838400000000000000 : Int) = (534218133597366253697209804299087730072989 : Int) * 93750000000 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo)))) = N3.frac (534218133597366253697209804299087730072989) (56607891790657654422564660838400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (17094980329157188907342960175837 : Int) * (56607891790657654422564660838400000000000000 : Int) = (534218135280463826578081775859125263274721 : Int) * 93750000000 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi)))) = N3.frac (534218135280463826578081775859125263274721) (56607891790657654422564660838400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-4783134384250219568266950101177954732943129 : Int) * 56607891790657654422564660838400000000000000 + (534218133597366253697209804299087730072989 : Int) * 113215783581315308845129321676800000000000000) * (113215783581315308845129321676800000000000000 : Int) = (-3714698117055487060872530492579779272797151 : Int) * 113215783581315308845129321676800000000000000 * 56607891790657654422564660838400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo))))) = N3.frac (-3714698117055487060872530492579779272797151) (113215783581315308845129321676800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (4528631343252612353805172867072000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-191325374042698314477986846526316356787697 : Int) * 56607891790657654422564660838400000000000000 + (534218135280463826578081775859125263274721 : Int) * 4528631343252612353805172867072000000000000) * (113215783581315308845129321676800000000000000 : Int) = (-3714698080506530208793507611439658393142983 : Int) * 4528631343252612353805172867072000000000000 * 56607891790657654422564660838400000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi))))) = N3.frac (-3714698080506530208793507611439658393142983) (113215783581315308845129321676800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((1129694999419823544436440491591301 : Int) * 905726268650522470761034573414400 - (550246501376559850835862814059897 : Int) * 1811452537301044941522069146828800) * (1811452537301044941522069146828800 : Int) = (29201996666703842764714863471507 : Int) * 1811452537301044941522069146828800 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))) = N3.frac (29201996666703842764714863471507) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((1129694999467386909587364291788703 : Int) * 226431567162630617690258643353600 - (137561625343610915611042660990299 : Int) * 1811452537301044941522069146828800) * (1811452537301044941522069146828800 : Int) = (29201996718499584699023003866311 : Int) * 1811452537301044941522069146828800 * 226431567162630617690258643353600 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))) = N3.frac (29201996718499584699023003866311) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (29201996666703842764714863471507 : Int) * (56607891790657654422564660838400000000000000 : Int) = (912562395824761087508438202563022128842831 : Int) * 93750000000 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo)))) = N3.frac (912562395824761087508438202563022128842831) (56607891790657654422564660838400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (29201996718499584699023003866311 : Int) * (56607891790657654422564660838400000000000000 : Int) = (912562397443378022938302342589211082044563 : Int) * 93750000000 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi)))) = N3.frac (912562397443378022938302342589211082044563) (56607891790657654422564660838400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-3714698117055487060872530492579779272797151 : Int) * 56607891790657654422564660838400000000000000 + (912562395824761087508438202563022128842831 : Int) * 113215783581315308845129321676800000000000000) * (113215783581315308845129321676800000000000000 : Int) = (-1889573325405964885855654087453735015111489 : Int) * 113215783581315308845129321676800000000000000 * 56607891790657654422564660838400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))))) = N3.frac (-1889573325405964885855654087453735015111489) (113215783581315308845129321676800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-3714698080506530208793507611439658393142983 : Int) * 56607891790657654422564660838400000000000000 + (912562397443378022938302342589211082044563 : Int) * 113215783581315308845129321676800000000000000) * (113215783581315308845129321676800000000000000 : Int) = (-1889573285619774162916902926261236229053857 : Int) * 113215783581315308845129321676800000000000000 * 56607891790657654422564660838400000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))))) = N3.frac (-1889573285619774162916902926261236229053857) (113215783581315308845129321676800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (113215783581315308845129321676800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-338583844255331974111403670227097 : Int) * 113215783581315308845129321676800 - (-70755761488161655707273020577933 : Int) * 226431567162630617690258643353600) * (226431567162630617690258643353600 : Int) = (-197072321279008662696857629071231 : Int) * 226431567162630617690258643353600 * 113215783581315308845129321676800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo))) = N3.frac (-197072321279008662696857629071231) (226431567162630617690258643353600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-1354335377019211708053922510809687 : Int) * 181145253730104494152206914682880 - (-113209218381481886809975266944433 : Int) * 905726268650522470761034573414400) * (452863134325261235380517286707200 : Int) = (-394144642555901137002023088043761 : Int) * 905726268650522470761034573414400 * 181145253730104494152206914682880 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi))) = N3.frac (-394144642555901137002023088043761) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (14151972947664413605641165209600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-197072321279008662696857629071231 : Int) * (14151972947664413605641165209600000000000000 : Int) = (-9584884357169353386114809851145566182227907 : Int) * 187500000000 * 226431567162630617690258643353600 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo)))) = N3.frac (-9584884357169353386114809851145566182227907) (14151972947664413605641165209600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (28303945895328827211282330419200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-394144642555901137002023088043761 : Int) * (28303945895328827211282330419200000000000000 : Int) = (-19169768714235783028901722135069904172718317 : Int) * 187500000000 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi)))) = N3.frac (-19169768714235783028901722135069904172718317) (28303945895328827211282330419200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (14151972947664413605641165209600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (14151972947664413605641165209600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 14151972947664413605641165209600000000000000 + (-9584884357169353386114809851145566182227907 : Int) * 1) * (14151972947664413605641165209600000000000000 : Int) = (-9584884357169353386114809851145566182227907 : Int) * 1 * 14151972947664413605641165209600000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo))))) = N3.frac (-9584884357169353386114809851145566182227907) (14151972947664413605641165209600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (28303945895328827211282330419200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (28303945895328827211282330419200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 28303945895328827211282330419200000000000000 + (-19169768714235783028901722135069904172718317 : Int) * 1) * (28303945895328827211282330419200000000000000 : Int) = (-19169768714235783028901722135069904172718317 : Int) * 1 * 28303945895328827211282330419200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi))))) = N3.frac (-19169768714235783028901722135069904172718317) (28303945895328827211282330419200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (9057262686505224707610345734144 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-1786936470832937346187401766670187 : Int) * 905726268650522470761034573414400 - (-1354335377019211708053922510809687 : Int) * 905726268650522470761034573414400) * (9057262686505224707610345734144 : Int) = (-4326010938137256381334792558605 : Int) * 905726268650522470761034573414400 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo))) = N3.frac (-4326010938137256381334792558605) (9057262686505224707610345734144) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-893468235415410578897854798285743 : Int) * 226431567162630617690258643353600 - (-338583844255331974111403670227097 : Int) * 452863134325261235380517286707200) * (452863134325261235380517286707200 : Int) = (-216300546904746630675047457831549 : Int) * 452863134325261235380517286707200 * 226431567162630617690258643353600 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi))) = N3.frac (-216300546904746630675047457831549) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (9057262686505224707610345734144 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (181145253730104494152206914682880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-4326010938137256381334792558605 : Int) * (181145253730104494152206914682880000000000 : Int) = (-18805996560534119794448426212641268138967 : Int) * 300000000000 * 9057262686505224707610345734144 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo)))) = N3.frac (-18805996560534119794448426212641268138967) (181145253730104494152206914682880000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (45286313432526123538051728670720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-216300546904746630675047457831549 : Int) * (45286313432526123538051728670720000000000000 : Int) = (-4701499140087532571138135757056776198704323 : Int) * 300000000000 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi)))) = N3.frac (-4701499140087532571138135757056776198704323) (45286313432526123538051728670720000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (14151972947664413605641165209600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (181145253730104494152206914682880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-9584884357169353386114809851145566182227907 : Int) * 181145253730104494152206914682880000000000 + (-18805996560534119794448426212641268138967 : Int) * 14151972947664413605641165209600000000000000) * (113215783581315308845129321676800000000000000 : Int) = (-88432822707688651960448745192065322044677631 : Int) * 14151972947664413605641165209600000000000000 * 181145253730104494152206914682880000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo))))) = N3.frac (-88432822707688651960448745192065322044677631) (113215783581315308845129321676800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (28303945895328827211282330419200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (45286313432526123538051728670720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (226431567162630617690258643353600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-19169768714235783028901722135069904172718317 : Int) * 45286313432526123538051728670720000000000000 + (-4701499140087532571138135757056776198704323 : Int) * 28303945895328827211282330419200000000000000) * (226431567162630617690258643353600000000000000 : Int) = (-176865645414323927086904455865843114375268151 : Int) * 28303945895328827211282330419200000000000000 * 45286313432526123538051728670720000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi))))) = N3.frac (-176865645414323927086904455865843114375268151) (226431567162630617690258643353600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-2071909786364527061901377004011043 : Int) * 452863134325261235380517286707200 - (-893468235415410578897854798285743 : Int) * 905726268650522470761034573414400) * (905726268650522470761034573414400 : Int) = (-284973315533705904105667407439557 : Int) * 905726268650522470761034573414400 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo))) = N3.frac (-284973315533705904105667407439557) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-1035954893181205436754842416956171 : Int) * 905726268650522470761034573414400 - (-1786936470832937346187401766670187 : Int) * 452863134325261235380517286707200) * (181145253730104494152206914682880 : Int) = (-56994663105894705464456613448431 : Int) * 452863134325261235380517286707200 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi))) = N3.frac (-56994663105894705464456613448431) (181145253730104494152206914682880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (452863134325261235380517286707200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-284973315533705904105667407439557 : Int) * (452863134325261235380517286707200000000000000 : Int) = (-635256413424078309255240978219399776045073 : Int) * 500000000000 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo)))) = N3.frac (-635256413424078309255240978219399776045073) (452863134325261235380517286707200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (90572626865052247076103457341440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-56994663105894705464456613448431 : Int) * (90572626865052247076103457341440000000000000 : Int) = (-127051282682928717109827983218691840843859 : Int) * 500000000000 * 181145253730104494152206914682880 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi)))) = N3.frac (-127051282682928717109827983218691840843859) (90572626865052247076103457341440000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (452863134325261235380517286707200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (452863134325261235380517286707200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-88432822707688651960448745192065322044677631 : Int) * 452863134325261235380517286707200000000000000 + (-635256413424078309255240978219399776045073 : Int) * 113215783581315308845129321676800000000000000) * (452863134325261235380517286707200000000000000 : Int) = (-354366547244178686151050221746480687954755597 : Int) * 113215783581315308845129321676800000000000000 * 452863134325261235380517286707200000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo))))) = N3.frac (-354366547244178686151050221746480687954755597) (452863134325261235380517286707200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (226431567162630617690258643353600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (90572626865052247076103457341440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (452863134325261235380517286707200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-176865645414323927086904455865843114375268151 : Int) * 90572626865052247076103457341440000000000000 + (-127051282682928717109827983218691840843859 : Int) * 226431567162630617690258643353600000000000000) * (452863134325261235380517286707200000000000000 : Int) = (-354366547242062497759358051647779687954755597 : Int) * 226431567162630617690258643353600000000000000 * 90572626865052247076103457341440000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi))))) = N3.frac (-354366547242062497759358051647779687954755597) (452863134325261235380517286707200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-2282040405436808159006931289079787 : Int) * 452863134325261235380517286707200 - (-1035954893181205436754842416956171 : Int) * 905726268650522470761034573414400) * (181145253730104494152206914682880 : Int) = (-42026123814879457099449291033489 : Int) * 905726268650522470761034573414400 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo))) = N3.frac (-42026123814879457099449291033489) (181145253730104494152206914682880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-1141020202564311939088928609490543 : Int) * 905726268650522470761034573414400 - (-2071909786364527061901377004011043 : Int) * 452863134325261235380517286707200) * (905726268650522470761034573414400 : Int) = (-210130618764096816276480214970043 : Int) * 452863134325261235380517286707200 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi))) = N3.frac (-210130618764096816276480214970043) (905726268650522470761034573414400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-42026123814879457099449291033489 : Int) * (1 : Int) = (0 : Int) * 1 * 181145253730104494152206914682880 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-210130618764096816276480214970043 : Int) * (1 : Int) = (0 : Int) * 1 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (452863134325261235380517286707200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (452863134325261235380517286707200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-354366547244178686151050221746480687954755597 : Int) * 1 + (0 : Int) * 452863134325261235380517286707200000000000000) * (452863134325261235380517286707200000000000000 : Int) = (-354366547244178686151050221746480687954755597 : Int) * 452863134325261235380517286707200000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo))))) = N3.frac (-354366547244178686151050221746480687954755597) (452863134325261235380517286707200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (452863134325261235380517286707200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (452863134325261235380517286707200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-354366547242062497759358051647779687954755597 : Int) * 1 + (0 : Int) * 452863134325261235380517286707200000000000000) * (452863134325261235380517286707200000000000000 : Int) = (-354366547242062497759358051647779687954755597 : Int) * 452863134325261235380517286707200000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi))))) = N3.frac (-354366547242062497759358051647779687954755597) (452863134325261235380517286707200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (905726268650522470761034573414400 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((616314732557645717507296535890137 : Int) * 905726268650522470761034573414400 - (550246501376559850835862814059897 : Int) * 1811452537301044941522069146828800) * (1811452537301044941522069146828800 : Int) = (-484178270195473984164429092229657 : Int) * 1811452537301044941522069146828800 * 905726268650522470761034573414400 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))) = N3.frac (-484178270195473984164429092229657) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (226431567162630617690258643353600 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((616314732561878094290680876087539 : Int) * 226431567162630617690258643353600 - (137561625343610915611042660990299 : Int) * 1811452537301044941522069146828800) * (1811452537301044941522069146828800 : Int) = (-484178270187009230597660411834853 : Int) * 1811452537301044941522069146828800 * 226431567162630617690258643353600 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))) = N3.frac (-484178270187009230597660411834853) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (36229050746020898830441382936576 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((74149569204386418008674410489003 : Int) * 36229050746020898830441382936576 - (16457046264640957876492774040955 : Int) * 1811452537301044941522069146828800) * (1811452537301044941522069146828800 : Int) = (-748702744027661475815964291558747 : Int) * 1811452537301044941522069146828800 * 36229050746020898830441382936576 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.lo))) = N3.frac (-748702744027661475815964291558747) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (362290507460208988304413829365760 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((14829913841723758958411750137281 : Int) * 452863134325261235380517286707200 - (205713078306953879260313590462587 : Int) * 362290507460208988304413829365760) * (1811452537301044941522069146828800 : Int) = (-748702744019196722249195611163943 : Int) * 362290507460208988304413829365760 * 452863134325261235380517286707200 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.hi))) = N3.frac (-748702744019196722249195611163943) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-484178270195473984164429092229657 : Int) * 1811452537301044941522069146828800 + (-748702744027661475815964291558747 : Int) * 1811452537301044941522069146828800) * (452863134325261235380517286707200 : Int) = (-308220253555783864995098345947101 : Int) * 1811452537301044941522069146828800 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.lo)))) = N3.frac (-308220253555783864995098345947101) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-484178270187009230597660411834853 : Int) * 1811452537301044941522069146828800 + (-748702744019196722249195611163943 : Int) * 1811452537301044941522069146828800) * (452863134325261235380517286707200 : Int) = (-308220253551551488211714005749699 : Int) * 1811452537301044941522069146828800 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.hi)))) = N3.frac (-308220253551551488211714005749699) (452863134325261235380517286707200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (2699274625332720490577920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-6877934661514200000 : Int) * (157148464642155793327314923 : Int) * (2699274625332720490577920000000000000000 : Int) = (-5404284359830110166034441679465757182033 : Int) * 8237532425942140169 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G025082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-5404284359830110166034441679465757182033) (2699274625332720490577920000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (21594197002661763924623360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-6877934661514200000 : Int) * (1257187716482548928405104471 : Int) * (21594197002661763924623360000000000000000 : Int) = (-43234274856126051000606010747014370249941 : Int) * 8237532425942140169 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G025082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-43234274856126051000606010747014370249941) (21594197002661763924623360000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (181145253730104494152206914682880 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (362290507460208988304413829365760 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (362290507460208988304413829365760 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-113209218381481886809975266944433 : Int) * 362290507460208988304413829365760 - (14829913841723758958411750137281 : Int) * 181145253730104494152206914682880) * (362290507460208988304413829365760 : Int) = (-241248350604687532578362284026147 : Int) * 181145253730104494152206914682880 * 362290507460208988304413829365760 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo))) = N3.frac (-241248350604687532578362284026147) (362290507460208988304413829365760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (113215783581315308845129321676800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-70755761488161655707273020577933 : Int) * 1811452537301044941522069146828800 - (74149569204386418008674410489003 : Int) * 113215783581315308845129321676800) * (1811452537301044941522069146828800 : Int) = (-1206241753014972909325042739735931 : Int) * 113215783581315308845129321676800 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi))) = N3.frac (-1206241753014972909325042739735931) (1811452537301044941522069146828800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (2699274625332720490577920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (362290507460208988304413829365760 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (11056228865362823129407160320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-5404284359830110166034441679465757182033 : Int) * 362290507460208988304413829365760 + (-241248350604687532578362284026147 : Int) * 2699274625332720490577920000000000000000) * (11056228865362823129407160320000000000000000 : Int) = (-29498264124970074006750726806413122032841543 : Int) * 2699274625332720490577920000000000000000 * 362290507460208988304413829365760 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)))) = N3.frac (-29498264124970074006750726806413122032841543) (11056228865362823129407160320000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (21594197002661763924623360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (1811452537301044941522069146828800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (11056228865362823129407160320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-43234274856126051000606010747014370249941 : Int) * 1811452537301044941522069146828800 + (-1206241753014972909325042739735931 : Int) * 21594197002661763924623360000000000000000) * (11056228865362823129407160320000000000000000 : Int) = (-29498264113390816123327384068242420800391667 : Int) * 21594197002661763924623360000000000000000 * 1811452537301044941522069146828800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)))) = N3.frac (-29498264113390816123327384068242420800391667) (11056228865362823129407160320000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (11056228865362823129407160320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (11056228865362823129407160320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-29498264124970074006750726806413122032841543 : Int) * 1 + (0 : Int) * 11056228865362823129407160320000000000000000) * (11056228865362823129407160320000000000000000 : Int) = (-29498264124970074006750726806413122032841543 : Int) * 11056228865362823129407160320000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)))) + (0 : Rat)) = N3.frac (-29498264124970074006750726806413122032841543) (11056228865362823129407160320000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (11056228865362823129407160320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (11056228865362823129407160320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-29498264113390816123327384068242420800391667 : Int) * 1 + (0 : Int) * 11056228865362823129407160320000000000000000) * (11056228865362823129407160320000000000000000 : Int) = (-29498264113390816123327384068242420800391667 : Int) * 11056228865362823129407160320000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)))) + (0 : Rat)) = N3.frac (-29498264113390816123327384068242420800391667) (11056228865362823129407160320000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (11056228865362823129407160320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (11056228865362823129407160320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-308220253555783864995098345947101 : Int) * 11056228865362823129407160320000000000000000 - (-29498264113390816123327384068242420800391667 : Int) * 452863134325261235380517286707200) * (11056228865362823129407160320000000000000000 : Int) = (21973355579314061606845490856643275292579167 : Int) * 452863134325261235380517286707200 * 11056228865362823129407160320000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.lo)))) - (((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)))) + (0 : Rat))) = N3.frac (21973355579314061606845490856643275292579167) (11056228865362823129407160320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (452863134325261235380517286707200 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (11056228865362823129407160320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (11056228865362823129407160320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-308220253551551488211714005749699 : Int) * 11056228865362823129407160320000000000000000 - (-29498264124970074006750726806413122032841543 : Int) * 452863134325261235380517286707200) * (11056228865362823129407160320000000000000000 : Int) = (21973355590996649001581927837914611290654043 : Int) * 452863134325261235380517286707200 * 11056228865362823129407160320000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.hi)))) - (((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)))) + (0 : Rat))) = N3.frac (21973355590996649001581927837914611290654043) (11056228865362823129407160320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-1889573325405964885855654087453735015111489 : Int) * (56607891790657654422564660838400000000000000 : Int) = (-1889573325405964885855654087453735015111489 : Int) * 1 * 113215783581315308845129321676800000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo)))))) = N3.frac (-1889573325405964885855654087453735015111489) (56607891790657654422564660838400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (113215783581315308845129321676800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-1889573285619774162916902926261236229053857 : Int) * (56607891790657654422564660838400000000000000 : Int) = (-1889573285619774162916902926261236229053857 : Int) * 1 * 113215783581315308845129321676800000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi)))))) = N3.frac (-1889573285619774162916902926261236229053857) (56607891790657654422564660838400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (11056228865362823129407160320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (1415197294766441360564116520960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((21973355579314061606845490856643275292579167 : Int) * 56607891790657654422564660838400000000000000 - (-1889573285619774162916902926261236229053857 : Int) * 11056228865362823129407160320000000000000000) * (1415197294766441360564116520960000000000000000 : Int) = (2859828846292694239749145402806870143176479801 : Int) * 11056228865362823129407160320000000000000000 * 56607891790657654422564660838400000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.lo)))) - (((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))))))) = N3.frac (2859828846292694239749145402806870143176479801) (1415197294766441360564116520960000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (11056228865362823129407160320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (56607891790657654422564660838400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (1415197294766441360564116520960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((21973355590996649001581927837914611290654043 : Int) * 56607891790657654422564660838400000000000000 - (-1889573325405964885855654087453735015111489 : Int) * 11056228865362823129407160320000000000000000) * (1415197294766441360564116520960000000000000000 : Int) = (2859828848782720194348878115439413620581504729 : Int) * 11056228865362823129407160320000000000000000 * 56607891790657654422564660838400000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.hi)))) - (((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))))))) = N3.frac (2859828848782720194348878115439413620581504729) (1415197294766441360564116520960000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (1415197294766441360564116520960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (452863134325261235380517286707200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (11321578358131530884512932167680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((2859828846292694239749145402806870143176479801 : Int) * 452863134325261235380517286707200000000000000 - (-354366547242062497759358051647779687954755597 : Int) * 1415197294766441360564116520960000000000000000) * (11321578358131530884512932167680000000000000000 : Int) = (31737794451393116361977114513649453344280728333 : Int) * 1415197294766441360564116520960000000000000000 * 452863134325261235380517286707200000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.lo)))) - (((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi)))))) = N3.frac (31737794451393116361977114513649453344280728333) (11321578358131530884512932167680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (1415197294766441360564116520960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (452863134325261235380517286707200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (11321578358131530884512932167680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((2859828848782720194348878115439413620581504729 : Int) * 452863134325261235380517286707200000000000000 - (-354366547244178686151050221746480687954755597 : Int) * 1415197294766441360564116520960000000000000000) * (11321578358131530884512932167680000000000000000 : Int) = (31737794471366228708567280467177326163520927757 : Int) * 1415197294766441360564116520960000000000000000 * 452863134325261235380517286707200000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.hi)))) - (((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo)))))) = N3.frac (31737794471366228708567280467177326163520927757) (11321578358131530884512932167680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (111909651025 : Int) * (549755813888 : Int) = (111909651025 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G025082FS48.d.lo) = N3.frac (111909651025) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (111909651885 : Int) * (549755813888 : Int) = (111909651885 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G025082FS48.d.hi) = N3.frac (111909651885) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (11321578358131530884512932167680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (11321578358131530884512932167680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((31737794451393116361977114513649453344280728333 : Int) * 549755813888 - (111909651885 : Int) * 11321578358131530884512932167680000000000000000) * (11321578358131530884512932167680000000000000000 : Int) = (29433145985946655238315451842236953344280728333 : Int) * 11321578358131530884512932167680000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.lo)))) - (((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G025082FS48.d.hi)) = N3.frac (29433145985946655238315451842236953344280728333) (11321578358131530884512932167680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (11321578358131530884512932167680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (11321578358131530884512932167680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((31737794471366228708567280467177326163520927757 : Int) * 549755813888 - (111909651025 : Int) * 11321578358131530884512932167680000000000000000) * (11321578358131530884512932167680000000000000000 : Int) = (29433146023630462300681219159114826163520927757 : Int) * 11321578358131530884512932167680000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.hi)))) - (((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G025082FS48.d.lo)) = N3.frac (29433146023630462300681219159114826163520927757) (11321578358131530884512932167680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G025082D.lo = N3.frac (29433145985946655238315451842236953344280728333) (11321578358131530884512932167680000000000000000) := by simp only [q11EdgeS005G025082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G025082D.hi = N3.frac (29433146023630462300681219159114826163520927757) (11321578358131530884512932167680000000000000000) := by simp only [q11EdgeS005G025082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (11321578358131530884512932167680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (11321578358131530884512932167680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (29433145985946655238315451842236953344280728333 : Int) * 11321578358131530884512932167680000000000000000 = (29433145985946655238315451842236953344280728333 : Int) * 11321578358131530884512932167680000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.lo)))) - (((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G025082FS48.d.hi)) = q11EdgeS005G025082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (11321578358131530884512932167680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (11321578358131530884512932167680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (29433146023630462300681219159114826163520927757 : Int) * 11321578358131530884512932167680000000000000000 = (29433146023630462300681219159114826163520927757 : Int) * 11321578358131530884512932167680000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E2.l.hi) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E2.a.hi)))) - (((q11EdgeS005G025082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * q11EdgeS005G025082E0.l.lo) + (q11EdgeS005G025082Yp * q11EdgeS005G025082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 0 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 5 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 6 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 7 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082PE.getD 8 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 0 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 1 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 2 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 4 dflt).l.hi) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G025082Xp * (q11EdgeS005G025082FE.getD 3 dflt).l.lo) + (q11EdgeS005G025082Yp * (q11EdgeS005G025082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G025082FS48.d.lo)) = q11EdgeS005G025082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G025082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G025082C q11LiteralS005G025082S = q11EdgeS005G025082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G025082C q11LiteralS005G025082S q11EdgeS005G025082X q11EdgeS005G025082Y q11EdgeS005G025082PE q11EdgeS005G025082FE q11EdgeS005G025082E0 q11EdgeS005G025082E2 q11LiteralS005G025082FS48 q11EdgeS005G025082W
    q11EdgeS005G025082X_exact q11EdgeS005G025082Y_exact q11EdgeS005G025082PE_exact q11EdgeS005G025082FE_exact q11EdgeS005G025082E0_exact q11EdgeS005G025082E2_exact q11LiteralS005G025082FS48_exact q11EdgeS005G025082WCore_exact
theorem q11EdgeS005G025082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G025082C q11LiteralS005G025082S = (q11EdgeS005G025082W, q11EdgeS005G025082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G025082C q11LiteralS005G025082S q11EdgeS005G025082X q11EdgeS005G025082Y q11EdgeS005G025082Xp q11EdgeS005G025082Yp q11EdgeS005G025082PE q11EdgeS005G025082FE q11EdgeS005G025082E0 q11EdgeS005G025082E2 q11LiteralS005G025082FS48 q11EdgeS005G025082W q11EdgeS005G025082D
    q11EdgeS005G025082X_exact q11EdgeS005G025082Y_exact q11EdgeS005G025082Xp_exact q11EdgeS005G025082Yp_exact q11EdgeS005G025082PE_exact q11EdgeS005G025082FE_exact q11EdgeS005G025082E0_exact q11EdgeS005G025082E2_exact q11LiteralS005G025082FS48_exact q11EdgeS005G025082WCore_exact q11EdgeS005G025082DCore_exact
def q11EdgeS005G025082TAtanMagnitude : Rat := ((2690266237 : Rat) / 1000000000)
def q11EdgeS005G025082TAtanReduced : Rat := ((1000000000 : Rat) / 2690266237)
def q11EdgeS005G025082TAtanRatio : Rat := ((1309733763 : Rat) / 11761064948)
def q11EdgeS005G025082TAtanDown : Rat := ((122443631429 : Rat) / 1099511627776)
def q11EdgeS005G025082TAtanUp : Rat := ((61221815715 : Rat) / 549755813888)
def q11EdgeS005G025082TAtanIndex : Nat := 1
theorem q11EdgeS005G025082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G025082T = q11EdgeS005G025082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G025082T = N3.frac (2690266237) (1000000000) := by simp only [q11LiteralS005G025082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (2690266237 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G025082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082TAtanMagnitude = N3.frac (2690266237) (1000000000) := by simp only [q11EdgeS005G025082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2690266237 : Int) * 1000000000 = (2690266237 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G025082T = q11EdgeS005G025082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G025082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082TAtanMagnitude = q11EdgeS005G025082TAtanReduced := by
  have hBridge1 : q11EdgeS005G025082TAtanMagnitude = N3.frac (2690266237) (1000000000) := by simp only [q11EdgeS005G025082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G025082TAtanReduced = N3.frac (1000000000) (2690266237) := by simp only [q11EdgeS005G025082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 1000000000 < (2690266237 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G025082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2690266237 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2690266237 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1000000000 * (2690266237 : Int) = (1000000000 : Int) * 1 * (2690266237 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G025082TAtanMagnitude) = N3.frac (1000000000) (2690266237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G025082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G025082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G025082TAtanMagnitude) = N3.frac (1000000000) (2690266237) := hBridge14.trans hBridge13
  have hInt16 : (2690266237 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2690266237 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000000000 : Int) * 2690266237 = (1000000000 : Int) * 2690266237 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G025082TAtanMagnitude) = q11EdgeS005G025082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G025082TAtanIndex_exact : atIdx q11EdgeS005G025082TAtanReduced = q11EdgeS005G025082TAtanIndex := by
  have hBridge1 : q11EdgeS005G025082TAtanReduced = N3.frac (1000000000) (2690266237) := by simp only [q11EdgeS005G025082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (2690266237 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 2690266237 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (2690266237 : Int) := by decide +kernel
  have hInt31 : 0 < (8 : Int) := by decide +kernel
  have hInt32 : (1000000000 : Int) * 8 < (3 : Int) * 2690266237 := by decide +kernel
  have hBridge33 : q11EdgeS005G025082TAtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge17] using N3.lt hInt30 hInt31 hInt32
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_pos hBridge33, q11EdgeS005G025082TAtanIndex]
theorem q11EdgeS005G025082TAtanRatio_exact : (q11EdgeS005G025082TAtanReduced - (q11EdgeS005G025082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082TAtanReduced * ((q11EdgeS005G025082TAtanIndex : Rat) / 4)) = q11EdgeS005G025082TAtanRatio := by
  have hBridge1 : q11EdgeS005G025082TAtanReduced = N3.frac (1000000000) (2690266237) := by simp only [q11EdgeS005G025082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G025082TAtanRatio = N3.frac (1309733763) (11761064948) := by simp only [q11EdgeS005G025082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge5 : (q11EdgeS005G025082TAtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G025082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G025082TAtanIndex : Rat) = N3.frac (1) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G025082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (2690266237 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (10761064948 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((1000000000 : Int) * 4 - (1 : Int) * 2690266237) * (10761064948 : Int) = (1309733763 : Int) * 2690266237 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G025082TAtanReduced - ((q11EdgeS005G025082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (1309733763) (10761064948) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (2690266237 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2690266237 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1000000000 : Int) * (1 : Int) * (2690266237 : Int) = (250000000 : Int) * 2690266237 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G025082TAtanReduced * ((q11EdgeS005G025082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (250000000) (2690266237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2690266237 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2690266237 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2690266237 + (250000000 : Int) * 1) * (2690266237 : Int) = (2940266237 : Int) * 1 * 2690266237 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G025082TAtanReduced * ((q11EdgeS005G025082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (2940266237) (2690266237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10761064948 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2690266237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11761064948 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2940266237 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1309733763 : Int) * 2690266237 * (11761064948 : Int) = (1309733763 : Int) * 10761064948 * (2940266237 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G025082TAtanReduced - ((q11EdgeS005G025082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082TAtanReduced * ((q11EdgeS005G025082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (1309733763) (11761064948) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (11761064948 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11761064948 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1309733763 : Int) * 11761064948 = (1309733763 : Int) * 11761064948 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082TAtanReduced - ((q11EdgeS005G025082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082TAtanReduced * ((q11EdgeS005G025082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082TAtanDown_exact : rdn q11EdgeS005G025082TAtanRatio = q11EdgeS005G025082TAtanDown := by
  have hBridge1 : q11EdgeS005G025082TAtanRatio = N3.frac (1309733763) (11761064948) := by simp only [q11EdgeS005G025082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (11761064948 : Nat) := by decide +kernel
  have hInt3 : (122443631429 : Int) * 11761064948 ≤ (1309733763 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1309733763 : Int) * 1099511627776 < ((122443631429 : Int)+1) * 11761064948 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G025082TAtanRatio * (1099511627776 : Rat)⌋ = (122443631429 : Int) := N3.floor_mul (122443631429 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G025082TAtanRatio) = N3.frac (122443631429) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (122443631429 : Int) * 1099511627776 = (122443631429 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G025082TAtanRatio) = q11EdgeS005G025082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G025082TAtanUp_exact : rup q11EdgeS005G025082TAtanRatio = q11EdgeS005G025082TAtanUp := by
  have hBridge1 : q11EdgeS005G025082TAtanRatio = N3.frac (1309733763) (11761064948) := by simp only [q11EdgeS005G025082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G025082TAtanRatio) = N3.frac (-1309733763) (11761064948) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (1309733763) (11761064948))
  have hInt3 : 0 < (11761064948 : Nat) := by decide +kernel
  have hInt4 : (-122443631430 : Int) * 11761064948 ≤ (-1309733763 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-1309733763 : Int) * 1099511627776 < ((-122443631430 : Int)+1) * 11761064948 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G025082TAtanRatio) * (1099511627776 : Rat)⌋ = (-122443631430 : Int) := N3.floor_mul (-122443631430 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G025082TAtanRatio) = N3.frac (122443631430) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082TAtanUp = N3.frac (61221815715) (549755813888) := by simp only [q11EdgeS005G025082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (122443631430 : Int) * 549755813888 = (61221815715 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G025082TAtanRatio) = q11EdgeS005G025082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G025082TAtanH0 : Rat := ((1272968757076421501090731754638478355266267328749770989639836341494814213253986476489583377407798811759177099138620093536699 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G025082TAtanH1 : Rat := ((349838423227367427098505780271125622962315503239661830322394047371748190611988426461784726086935181 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G025082TAtanH2 : Rat := ((173383198509980830758076532917994322522677695166850345606546382288998545899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G025082TAtanH3 : Rat := ((143307216966778449454403834034611647358417565810895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G025082TAtanH4 : Rat := ((13163252029863233752529567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G025082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082TAtanP1 : Rat := ((14992442877520796582041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G025082TAtanP2 : Rat := ((224773343435724063142844302223779588043725681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G025082TAtanP3 : Rat := ((3369901511849457126798687228255749721729325475616139601320215094921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G025082TAtanP4 : Rat := ((50523055919273957786175859880391912702596952302198398927508190788858897760310791178913761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G025082TAtanP5 : Rat := ((757464029867503770259975149962474710512307744156054081144933046643293458580512207972740578813597176639900366201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G025082TAtanP6 : Rat := ((11356236199565256831978806776899986754998938498349082190507739517366983767553710844796521462526049544807890427690141840057265039996241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G025082TAtanH6_exact : hsum (-q11EdgeS005G025082TAtanDown ^ 2) 6 0 = q11EdgeS005G025082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G025082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G025082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G025082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G025082TAtanH5_exact : hsum (-q11EdgeS005G025082TAtanDown ^ 2) 5 1 = q11EdgeS005G025082TAtanH5 := by
  have hBridge1 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122443631429 : Int) * (122443631429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082TAtanDown ^ 2) = (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) := pow_two q11EdgeS005G025082TAtanDown
  have hBridge8 : (q11EdgeS005G025082TAtanDown ^ 2) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082TAtanDown ^ 2)) = N3.frac (-14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-14992442877520796582041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH6)) = q11EdgeS005G025082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G025082TAtanDown ^ 2) 5 0 q11EdgeS005G025082TAtanH6 q11EdgeS005G025082TAtanH5
    q11EdgeS005G025082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_dd8f7455c3189b43 : q11EdgeS005G025082TAtanH4 = N3.frac (13163252029863233752529567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082TAtanH4_exact : hsum (-q11EdgeS005G025082TAtanDown ^ 2) 4 2 = q11EdgeS005G025082TAtanH4 := by
  have hBridge1 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122443631429 : Int) * (122443631429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082TAtanDown ^ 2) = (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) := pow_two q11EdgeS005G025082TAtanDown
  have hBridge8 : (q11EdgeS005G025082TAtanDown ^ 2) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082TAtanDown ^ 2)) = N3.frac (-14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-14992442877520796582041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14992442877520796582041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH5) = N3.frac (-14992442877520796582041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14992442877520796582041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13163252029863233752529567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH5)) = N3.frac (13163252029863233752529567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082TAtanH4 = N3.frac (13163252029863233752529567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd8f7455c3189b43
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13163252029863233752529567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13163252029863233752529567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH5)) = q11EdgeS005G025082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G025082TAtanDown ^ 2) 4 1 q11EdgeS005G025082TAtanH5 q11EdgeS005G025082TAtanH4
    q11EdgeS005G025082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_54c6d0dbc2a3a838 : q11EdgeS005G025082TAtanH3 = N3.frac (143307216966778449454403834034611647358417565810895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082TAtanH3_exact : hsum (-q11EdgeS005G025082TAtanDown ^ 2) 3 3 = q11EdgeS005G025082TAtanH3 := by
  have hBridge1 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122443631429 : Int) * (122443631429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082TAtanDown ^ 2) = (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) := pow_two q11EdgeS005G025082TAtanDown
  have hBridge8 : (q11EdgeS005G025082TAtanDown ^ 2) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082TAtanDown ^ 2)) = N3.frac (-14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082TAtanH4 = N3.frac (13163252029863233752529567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd8f7455c3189b43
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-14992442877520796582041 : Int) * (13163252029863233752529567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-197349304140134206822994914900053083931393706247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH4) = N3.frac (-197349304140134206822994914900053083931393706247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-197349304140134206822994914900053083931393706247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143307216966778449454403834034611647358417565810895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH4)) = N3.frac (143307216966778449454403834034611647358417565810895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082TAtanH3 = N3.frac (143307216966778449454403834034611647358417565810895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_54c6d0dbc2a3a838
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (143307216966778449454403834034611647358417565810895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143307216966778449454403834034611647358417565810895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH4)) = q11EdgeS005G025082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G025082TAtanDown ^ 2) 3 2 q11EdgeS005G025082TAtanH4 q11EdgeS005G025082TAtanH3
    q11EdgeS005G025082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_c1668c9d2aa88860 : q11EdgeS005G025082TAtanH2 = N3.frac (173383198509980830758076532917994322522677695166850345606546382288998545899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082TAtanH2_exact : hsum (-q11EdgeS005G025082TAtanDown ^ 2) 2 4 = q11EdgeS005G025082TAtanH2 := by
  have hBridge1 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122443631429 : Int) * (122443631429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082TAtanDown ^ 2) = (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) := pow_two q11EdgeS005G025082TAtanDown
  have hBridge8 : (q11EdgeS005G025082TAtanDown ^ 2) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082TAtanDown ^ 2)) = N3.frac (-14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082TAtanH3 = N3.frac (143307216966778449454403834034611647358417565810895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_54c6d0dbc2a3a838
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-14992442877520796582041 : Int) * (143307216966778449454403834034611647358417565810895 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-306932180615843574133983931110922108848642124767186249498526327794162385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH3) = N3.frac (-306932180615843574133983931110922108848642124767186249498526327794162385) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-306932180615843574133983931110922108848642124767186249498526327794162385 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173383198509980830758076532917994322522677695166850345606546382288998545899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH3)) = N3.frac (173383198509980830758076532917994322522677695166850345606546382288998545899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082TAtanH2 = N3.frac (173383198509980830758076532917994322522677695166850345606546382288998545899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1668c9d2aa88860
  have hInt23 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (173383198509980830758076532917994322522677695166850345606546382288998545899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173383198509980830758076532917994322522677695166850345606546382288998545899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH3)) = q11EdgeS005G025082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G025082TAtanDown ^ 2) 2 3 q11EdgeS005G025082TAtanH3 q11EdgeS005G025082TAtanH2
    q11EdgeS005G025082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_f2a6ccabd0f0b9a5 : q11EdgeS005G025082TAtanH1 = N3.frac (349838423227367427098505780271125622962315503239661830322394047371748190611988426461784726086935181) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082TAtanH1_exact : hsum (-q11EdgeS005G025082TAtanDown ^ 2) 1 5 = q11EdgeS005G025082TAtanH1 := by
  have hBridge1 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122443631429 : Int) * (122443631429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082TAtanDown ^ 2) = (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) := pow_two q11EdgeS005G025082TAtanDown
  have hBridge8 : (q11EdgeS005G025082TAtanDown ^ 2) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082TAtanDown ^ 2)) = N3.frac (-14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082TAtanH2 = N3.frac (173383198509980830758076532917994322522677695166850345606546382288998545899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c1668c9d2aa88860
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (-14992442877520796582041 : Int) * (173383198509980830758076532917994322522677695166850345606546382288998545899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2599437699582736496672801246850475947130742949185876718867817918918064141817264292004018257599859 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH2) = N3.frac (-2599437699582736496672801246850475947130742949185876718867817918918064141817264292004018257599859) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2599437699582736496672801246850475947130742949185876718867817918918064141817264292004018257599859 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349838423227367427098505780271125622962315503239661830322394047371748190611988426461784726086935181 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH2)) = N3.frac (349838423227367427098505780271125622962315503239661830322394047371748190611988426461784726086935181) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082TAtanH1 = N3.frac (349838423227367427098505780271125622962315503239661830322394047371748190611988426461784726086935181) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2a6ccabd0f0b9a5
  have hInt23 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (349838423227367427098505780271125622962315503239661830322394047371748190611988426461784726086935181 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349838423227367427098505780271125622962315503239661830322394047371748190611988426461784726086935181 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH2)) = q11EdgeS005G025082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G025082TAtanDown ^ 2) 1 4 q11EdgeS005G025082TAtanH2 q11EdgeS005G025082TAtanH1
    q11EdgeS005G025082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_1e436205f42ceec3 : q11EdgeS005G025082TAtanH0 = N3.frac (1272968757076421501090731754638478355266267328749770989639836341494814213253986476489583377407798811759177099138620093536699) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082TAtanH0_exact : hsum (-q11EdgeS005G025082TAtanDown ^ 2) 0 6 = q11EdgeS005G025082TAtanH0 := by
  have hBridge1 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (122443631429 : Int) * (122443631429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082TAtanDown ^ 2) = (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) := pow_two q11EdgeS005G025082TAtanDown
  have hBridge8 : (q11EdgeS005G025082TAtanDown ^ 2) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082TAtanDown ^ 2)) = N3.frac (-14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082TAtanH1 = N3.frac (349838423227367427098505780271125622962315503239661830322394047371748190611988426461784726086935181) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2a6ccabd0f0b9a5
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (-14992442877520796582041 : Int) * (349838423227367427098505780271125622962315503239661830322394047371748190611988426461784726086935181 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5244932576598250788948235503012522526937038700694649211340039992806359644349914852091072465869414801594970987889915684421 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH1) = N3.frac (-5244932576598250788948235503012522526937038700694649211340039992806359644349914852091072465869414801594970987889915684421) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5244932576598250788948235503012522526937038700694649211340039992806359644349914852091072465869414801594970987889915684421 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1272968757076421501090731754638478355266267328749770989639836341494814213253986476489583377407798811759177099138620093536699 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH1)) = N3.frac (1272968757076421501090731754638478355266267328749770989639836341494814213253986476489583377407798811759177099138620093536699) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082TAtanH0 = N3.frac (1272968757076421501090731754638478355266267328749770989639836341494814213253986476489583377407798811759177099138620093536699) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e436205f42ceec3
  have hInt23 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (1272968757076421501090731754638478355266267328749770989639836341494814213253986476489583377407798811759177099138620093536699 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1272968757076421501090731754638478355266267328749770989639836341494814213253986476489583377407798811759177099138620093536699 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G025082TAtanDown ^ 2)) * q11EdgeS005G025082TAtanH1)) = q11EdgeS005G025082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G025082TAtanDown ^ 2) 0 5 q11EdgeS005G025082TAtanH1 q11EdgeS005G025082TAtanH0
    q11EdgeS005G025082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G025082TAtanP0_exact : (q11EdgeS005G025082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G025082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_8b1c1de34bc129f0 : q11EdgeS005G025082TAtanP1 = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082TAtanP1_exact : (q11EdgeS005G025082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082TAtanP1 := by
  have hBridge1 : q11EdgeS005G025082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (122443631429 : Int) * (122443631429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G025082TAtanDown ^ 2) = (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) := pow_two q11EdgeS005G025082TAtanDown
  have hBridge9 : (q11EdgeS005G025082TAtanDown ^ 2) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (14992442877520796582041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G025082TAtanP0 * (q11EdgeS005G025082TAtanDown ^ 2)) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G025082TAtanP1 = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b1c1de34bc129f0
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14992442877520796582041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14992442877520796582041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082TAtanP0 * (q11EdgeS005G025082TAtanDown ^ 2)) = q11EdgeS005G025082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082TAtanDown ^ 2) 0 q11EdgeS005G025082TAtanP0 q11EdgeS005G025082TAtanP1 q11EdgeS005G025082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_2c24b4dbf8999197 : q11EdgeS005G025082TAtanP2 = N3.frac (224773343435724063142844302223779588043725681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082TAtanP2_exact : (q11EdgeS005G025082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082TAtanP2 := by
  have hBridge1 : q11EdgeS005G025082TAtanP1 = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b1c1de34bc129f0
  have hBridge2 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (122443631429 : Int) * (122443631429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G025082TAtanDown ^ 2) = (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) := pow_two q11EdgeS005G025082TAtanDown
  have hBridge9 : (q11EdgeS005G025082TAtanDown ^ 2) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (14992442877520796582041 : Int) * (14992442877520796582041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (224773343435724063142844302223779588043725681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G025082TAtanP1 * (q11EdgeS005G025082TAtanDown ^ 2)) = N3.frac (224773343435724063142844302223779588043725681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G025082TAtanP2 = N3.frac (224773343435724063142844302223779588043725681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c24b4dbf8999197
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (224773343435724063142844302223779588043725681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (224773343435724063142844302223779588043725681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082TAtanP1 * (q11EdgeS005G025082TAtanDown ^ 2)) = q11EdgeS005G025082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082TAtanDown ^ 2) 1 q11EdgeS005G025082TAtanP1 q11EdgeS005G025082TAtanP2 q11EdgeS005G025082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_a4d70866ac16b0ce : q11EdgeS005G025082TAtanP3 = N3.frac (3369901511849457126798687228255749721729325475616139601320215094921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082TAtanP3_exact : (q11EdgeS005G025082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082TAtanP3 := by
  have hBridge1 : q11EdgeS005G025082TAtanP2 = N3.frac (224773343435724063142844302223779588043725681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c24b4dbf8999197
  have hBridge2 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (122443631429 : Int) * (122443631429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G025082TAtanDown ^ 2) = (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) := pow_two q11EdgeS005G025082TAtanDown
  have hBridge9 : (q11EdgeS005G025082TAtanDown ^ 2) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (224773343435724063142844302223779588043725681 : Int) * (14992442877520796582041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3369901511849457126798687228255749721729325475616139601320215094921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G025082TAtanP2 * (q11EdgeS005G025082TAtanDown ^ 2)) = N3.frac (3369901511849457126798687228255749721729325475616139601320215094921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G025082TAtanP3 = N3.frac (3369901511849457126798687228255749721729325475616139601320215094921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4d70866ac16b0ce
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3369901511849457126798687228255749721729325475616139601320215094921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3369901511849457126798687228255749721729325475616139601320215094921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082TAtanP2 * (q11EdgeS005G025082TAtanDown ^ 2)) = q11EdgeS005G025082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082TAtanDown ^ 2) 2 q11EdgeS005G025082TAtanP2 q11EdgeS005G025082TAtanP3 q11EdgeS005G025082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_13b814aba2019d17 : q11EdgeS005G025082TAtanP4 = N3.frac (50523055919273957786175859880391912702596952302198398927508190788858897760310791178913761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082TAtanP4_exact : (q11EdgeS005G025082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082TAtanP4 := by
  have hBridge1 : q11EdgeS005G025082TAtanP3 = N3.frac (3369901511849457126798687228255749721729325475616139601320215094921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4d70866ac16b0ce
  have hBridge2 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (122443631429 : Int) * (122443631429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G025082TAtanDown ^ 2) = (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) := pow_two q11EdgeS005G025082TAtanDown
  have hBridge9 : (q11EdgeS005G025082TAtanDown ^ 2) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (3369901511849457126798687228255749721729325475616139601320215094921 : Int) * (14992442877520796582041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (50523055919273957786175859880391912702596952302198398927508190788858897760310791178913761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G025082TAtanP3 * (q11EdgeS005G025082TAtanDown ^ 2)) = N3.frac (50523055919273957786175859880391912702596952302198398927508190788858897760310791178913761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G025082TAtanP4 = N3.frac (50523055919273957786175859880391912702596952302198398927508190788858897760310791178913761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13b814aba2019d17
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50523055919273957786175859880391912702596952302198398927508190788858897760310791178913761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (50523055919273957786175859880391912702596952302198398927508190788858897760310791178913761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082TAtanP3 * (q11EdgeS005G025082TAtanDown ^ 2)) = q11EdgeS005G025082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082TAtanDown ^ 2) 3 q11EdgeS005G025082TAtanP3 q11EdgeS005G025082TAtanP4 q11EdgeS005G025082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_798ea533344f9afd : q11EdgeS005G025082TAtanP5 = N3.frac (757464029867503770259975149962474710512307744156054081144933046643293458580512207972740578813597176639900366201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082TAtanP5_exact : (q11EdgeS005G025082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082TAtanP5 := by
  have hBridge1 : q11EdgeS005G025082TAtanP4 = N3.frac (50523055919273957786175859880391912702596952302198398927508190788858897760310791178913761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13b814aba2019d17
  have hBridge2 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (122443631429 : Int) * (122443631429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G025082TAtanDown ^ 2) = (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) := pow_two q11EdgeS005G025082TAtanDown
  have hBridge9 : (q11EdgeS005G025082TAtanDown ^ 2) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (50523055919273957786175859880391912702596952302198398927508190788858897760310791178913761 : Int) * (14992442877520796582041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (757464029867503770259975149962474710512307744156054081144933046643293458580512207972740578813597176639900366201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G025082TAtanP4 * (q11EdgeS005G025082TAtanDown ^ 2)) = N3.frac (757464029867503770259975149962474710512307744156054081144933046643293458580512207972740578813597176639900366201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G025082TAtanP5 = N3.frac (757464029867503770259975149962474710512307744156054081144933046643293458580512207972740578813597176639900366201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_798ea533344f9afd
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (757464029867503770259975149962474710512307744156054081144933046643293458580512207972740578813597176639900366201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (757464029867503770259975149962474710512307744156054081144933046643293458580512207972740578813597176639900366201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082TAtanP4 * (q11EdgeS005G025082TAtanDown ^ 2)) = q11EdgeS005G025082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082TAtanDown ^ 2) 4 q11EdgeS005G025082TAtanP4 q11EdgeS005G025082TAtanP5 q11EdgeS005G025082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa027487d6851816 : q11EdgeS005G025082TAtanP6 = N3.frac (11356236199565256831978806776899986754998938498349082190507739517366983767553710844796521462526049544807890427690141840057265039996241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082TAtanP6_exact : (q11EdgeS005G025082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082TAtanP6 := by
  have hBridge1 : q11EdgeS005G025082TAtanP5 = N3.frac (757464029867503770259975149962474710512307744156054081144933046643293458580512207972740578813597176639900366201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_798ea533344f9afd
  have hBridge2 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (122443631429 : Int) * (122443631429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14992442877520796582041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G025082TAtanDown ^ 2) = (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanDown) := pow_two q11EdgeS005G025082TAtanDown
  have hBridge9 : (q11EdgeS005G025082TAtanDown ^ 2) = N3.frac (14992442877520796582041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (757464029867503770259975149962474710512307744156054081144933046643293458580512207972740578813597176639900366201 : Int) * (14992442877520796582041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11356236199565256831978806776899986754998938498349082190507739517366983767553710844796521462526049544807890427690141840057265039996241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G025082TAtanP5 * (q11EdgeS005G025082TAtanDown ^ 2)) = N3.frac (11356236199565256831978806776899986754998938498349082190507739517366983767553710844796521462526049544807890427690141840057265039996241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G025082TAtanP6 = N3.frac (11356236199565256831978806776899986754998938498349082190507739517366983767553710844796521462526049544807890427690141840057265039996241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa027487d6851816
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11356236199565256831978806776899986754998938498349082190507739517366983767553710844796521462526049544807890427690141840057265039996241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11356236199565256831978806776899986754998938498349082190507739517366983767553710844796521462526049544807890427690141840057265039996241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082TAtanP5 * (q11EdgeS005G025082TAtanDown ^ 2)) = q11EdgeS005G025082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082TAtanDown ^ 2) 5 q11EdgeS005G025082TAtanP5 q11EdgeS005G025082TAtanP6 q11EdgeS005G025082TAtanP5_exact hBridge19
def q11EdgeS005G025082TAtanSeries : QI := ⟨((2449610029909643461537841379173844910327270874966098476787738283765526165201459261792056888277506453260059787914207753957473675729289863798562320214544473984293 : Rat) / (6435 * 2 ^ 520)), ((2449610029931108507270768622820378340326742550058920536867077685928572648280286586023280174698825713474767598117939332309817645161869968114581496340274415071963 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G025082TAtanShifted : QI := ⟨((749642652275382995203351634095224997381060192612350714444534619862927977753803336839166910951102797242548079958884826314675183432273360646521262231517646044999950159674241557 : Rat) / (613689422607421875 * 2 ^ 520)), ((749642652277430061489162316066724812703495591356448502819670825375877792873382718456816204546081432735837691917520923117732174169843578125987515141989382732717761159740362219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G025082TAtanPositive : QI := ⟨((2559124916074069499935547487914046395429280524919541005450012364148781800581574660487270359411045331762258997510743804655157713752975292646455880854955609287780084516280496661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2559124916076116566231890304166452047218483361513181594097405615444875176661316532081768963495956007635885530991438498083847682396725934654394290288363732227646980053865434603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G025082TAtanValue : QI := ⟨((1335810732709 : Rat) / 1099511627776), ((1335810732711 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_88746199fa0de318 : q11EdgeS005G025082TAtanSeries.lo = N3.frac (2449610029909643461537841379173844910327270874966098476787738283765526165201459261792056888277506453260059787914207753957473675729289863798562320214544473984293) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_47373e3d0ceacfe9 : q11EdgeS005G025082TAtanSeries.hi = N3.frac (2449610029931108507270768622820378340326742550058920536867077685928572648280286586023280174698825713474767598117939332309817645161869968114581496340274415071963) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G025082TAtanSeries_exact : atser q11EdgeS005G025082TAtanRatio = q11EdgeS005G025082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G025082TAtanRatio q11EdgeS005G025082TAtanDown q11EdgeS005G025082TAtanUp q11EdgeS005G025082TAtanH0 q11EdgeS005G025082TAtanP6 q11EdgeS005G025082TAtanSeries
    q11EdgeS005G025082TAtanDown_exact q11EdgeS005G025082TAtanUp_exact q11EdgeS005G025082TAtanH0_exact q11EdgeS005G025082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G025082TAtanSeries.lo = N3.frac (2449610029909643461537841379173844910327270874966098476787738283765526165201459261792056888277506453260059787914207753957473675729289863798562320214544473984293) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88746199fa0de318
      have hBridge3 : q11EdgeS005G025082TAtanSeries.hi = N3.frac (2449610029931108507270768622820378340326742550058920536867077685928572648280286586023280174698825713474767598117939332309817645161869968114581496340274415071963) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47373e3d0ceacfe9
      have hBridge4 : q11EdgeS005G025082TAtanDown = N3.frac (122443631429) (1099511627776) := by simp only [q11EdgeS005G025082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G025082TAtanUp = N3.frac (61221815715) (549755813888) := by simp only [q11EdgeS005G025082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G025082TAtanH0 = N3.frac (1272968757076421501090731754638478355266267328749770989639836341494814213253986476489583377407798811759177099138620093536699) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e436205f42ceec3
      have hBridge7 : q11EdgeS005G025082TAtanP6 = N3.frac (11356236199565256831978806776899986754998938498349082190507739517366983767553710844796521462526049544807890427690141840057265039996241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa027487d6851816
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (122443631429 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G025082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt15 : (122443631429 : Int) * (1272968757076421501090731754638478355266267328749770989639836341494814213253986476489583377407798811759177099138620093536699 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (155866917312097589865804480452860304873616957958021334423616698453870810442501726892240920821085523137224831835266592112661077441312871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanH0) = N3.frac (155866917312097589865804480452860304873616957958021334423616698453870810442501726892240920821085523137224831835266592112661077441312871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (122443631429 : Int) * (11356236199565256831978806776899986754998938498349082190507739517366983767553710844796521462526049544807890427690141840057265039996241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1390498799640235997568537197729949409424071748778093744714957619836421304967772379641505496458827645775850556139108903280703628811066676549458389 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanP6) = N3.frac (1390498799640235997568537197729949409424071748778093744714957619836421304967772379641505496458827645775850556139108903280703628811066676549458389) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (1390498799640235997568537197729949409424071748778093744714957619836421304967772379641505496458827645775850556139108903280703628811066676549458389 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1390498799640235997568537197729949409424071748778093744714957619836421304967772379641505496458827645775850556139108903280703628811066676549458389 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (1390498799640235997568537197729949409424071748778093744714957619836421304967772379641505496458827645775850556139108903280703628811066676549458389) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt35 : ((155866917312097589865804480452860304873616957958021334423616698453870810442501726892240920821085523137224831835266592112661077441312871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1390498799640235997568537197729949409424071748778093744714957619836421304967772379641505496458827645775850556139108903280703628811066676549458389 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2449610029909643461537841379173844910327270874966098476787738283765526165201459261792056888277506453260059787914207753957473675729289863798562320214544473984293 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanH0) - ((q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (2449610029909643461537841379173844910327270874966098476787738283765526165201459261792056888277506453260059787914207753957473675729289863798562320214544473984293) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt40 : ((155866917312097589865804480452860304873616957958021334423616698453870810442501726892240920821085523137224831835266592112661077441312871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1390498799640235997568537197729949409424071748778093744714957619836421304967772379641505496458827645775850556139108903280703628811066676549458389 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2449610029911020055349485212811437762153023524881428307819028596572793973245097318883974982933351543701554027283525846008051393543537760391085276224328437789403 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanH0) + ((q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (2449610029911020055349485212811437762153023524881428307819028596572793973245097318883974982933351543701554027283525846008051393543537760391085276224328437789403) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((61221815715 : Int) * 1099511627776 - (122443631429 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G025082TAtanUp - q11EdgeS005G025082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt50 : ((2449610029911020055349485212811437762153023524881428307819028596572793973245097318883974982933351543701554027283525846008051393543537760391085276224328437789403 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2449610029931108507270768622820378340326742550058920536867077685928572648280286586023280174698825713474767598117939332309817645161869968114581496340274415071963 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanH0) + ((q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G025082TAtanUp - q11EdgeS005G025082TAtanDown)) = N3.frac (2449610029931108507270768622820378340326742550058920536867077685928572648280286586023280174698825713474767598117939332309817645161869968114581496340274415071963) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt54 : (2449610029909643461537841379173844910327270874966098476787738283765526165201459261792056888277506453260059787914207753957473675729289863798562320214544473984293 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2449610029909643461537841379173844910327270874966098476787738283765526165201459261792056888277506453260059787914207753957473675729289863798562320214544473984293 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanH0) - ((q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G025082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt58 : (2449610029931108507270768622820378340326742550058920536867077685928572648280286586023280174698825713474767598117939332309817645161869968114581496340274415071963 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2449610029931108507270768622820378340326742550058920536867077685928572648280286586023280174698825713474767598117939332309817645161869968114581496340274415071963 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanH0) + ((q11EdgeS005G025082TAtanDown * q11EdgeS005G025082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G025082TAtanUp - q11EdgeS005G025082TAtanDown)) = q11EdgeS005G025082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_f13bf6cc075b1440 : q11EdgeS005G025082TAtanShifted.lo = N3.frac (749642652275382995203351634095224997381060192612350714444534619862927977753803336839166910951102797242548079958884826314675183432273360646521262231517646044999950159674241557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_0d262a1551526a36 : q11EdgeS005G025082TAtanShifted.hi = N3.frac (749642652277430061489162316066724812703495591356448502819670825375877792873382718456816204546081432735837691917520923117732174169843578125987515141989382732717761159740362219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G025082TAtanShifted_exact : atanS q11EdgeS005G025082TAtanReduced = q11EdgeS005G025082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G025082TAtanReduced q11EdgeS005G025082TAtanRatio q11EdgeS005G025082TAtanIndex q11EdgeS005G025082TAtanSeries q11EdgeS005G025082TAtanShifted
    q11EdgeS005G025082TAtanIndex_exact q11EdgeS005G025082TAtanRatio_exact q11EdgeS005G025082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G025082TAtanShifted.lo = N3.frac (749642652275382995203351634095224997381060192612350714444534619862927977753803336839166910951102797242548079958884826314675183432273360646521262231517646044999950159674241557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f13bf6cc075b1440
      have hBridge3 : q11EdgeS005G025082TAtanShifted.hi = N3.frac (749642652277430061489162316066724812703495591356448502819670825375877792873382718456816204546081432735837691917520923117732174169843578125987515141989382732717761159740362219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d262a1551526a36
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
      have hBridge22 : q11EdgeS005G025082TAtanSeries.lo = N3.frac (2449610029909643461537841379173844910327270874966098476787738283765526165201459261792056888277506453260059787914207753957473675729289863798562320214544473984293) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88746199fa0de318
      have hBridge23 : q11EdgeS005G025082TAtanSeries.hi = N3.frac (2449610029931108507270768622820378340326742550058920536867077685928572648280286586023280174698825713474767598117939332309817645161869968114581496340274415071963) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47373e3d0ceacfe9
      have hInt24 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt27 : ((61244665781716038543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2449610029909643461537841379173844910327270874966098476787738283765526165201459261792056888277506453260059787914207753957473675729289863798562320214544473984293 : Int) * 250000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (749642652275382995203351634095224997381060192612350714444534619862927977753803336839166910951102797242548079958884826314675183432273360646521262231517646044999950159674241557 : Int) * 250000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G025082TAtanSeries.lo) = N3.frac (749642652275382995203351634095224997381060192612350714444534619862927977753803336839166910951102797242548079958884826314675183432273360646521262231517646044999950159674241557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt32 : ((122489331563432077087 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2449610029931108507270768622820378340326742550058920536867077685928572648280286586023280174698825713474767598117939332309817645161869968114581496340274415071963 : Int) * 500000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (749642652277430061489162316066724812703495591356448502819670825375877792873382718456816204546081432735837691917520923117732174169843578125987515141989382732717761159740362219 : Int) * 500000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G025082TAtanSeries.hi) = N3.frac (749642652277430061489162316066724812703495591356448502819670825375877792873382718456816204546081432735837691917520923117732174169843578125987515141989382732717761159740362219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt35 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt36 : (749642652275382995203351634095224997381060192612350714444534619862927977753803336839166910951102797242548079958884826314675183432273360646521262231517646044999950159674241557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (749642652275382995203351634095224997381060192612350714444534619862927977753803336839166910951102797242548079958884826314675183432273360646521262231517646044999950159674241557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G025082TAtanSeries.lo) = q11EdgeS005G025082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt39 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt40 : (749642652277430061489162316066724812703495591356448502819670825375877792873382718456816204546081432735837691917520923117732174169843578125987515141989382732717761159740362219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (749642652277430061489162316066724812703495591356448502819670825375877792873382718456816204546081432735837691917520923117732174169843578125987515141989382732717761159740362219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G025082TAtanSeries.hi) = q11EdgeS005G025082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G025082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_7c67ae1b7a4d0a40 : q11EdgeS005G025082TAtanPositive.lo = N3.frac (2559124916074069499935547487914046395429280524919541005450012364148781800581574660487270359411045331762258997510743804655157713752975292646455880854955609287780084516280496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a4cc049da8e8ae1 : q11EdgeS005G025082TAtanPositive.hi = N3.frac (2559124916076116566231890304166452047218483361513181594097405615444875176661316532081768963495956007635885530991438498083847682396725934654394290288363732227646980053865434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082TAtanPositive_exact : atanP q11EdgeS005G025082TAtanMagnitude = q11EdgeS005G025082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082TAtanMagnitude q11EdgeS005G025082TAtanReduced q11EdgeS005G025082TAtanShifted q11EdgeS005G025082TAtanPositive q11EdgeS005G025082TAtanReduced_exact q11EdgeS005G025082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G025082TAtanMagnitude = N3.frac (2690266237) (1000000000) := by simp only [q11EdgeS005G025082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082TAtanShifted.lo = N3.frac (749642652275382995203351634095224997381060192612350714444534619862927977753803336839166910951102797242548079958884826314675183432273360646521262231517646044999950159674241557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f13bf6cc075b1440
  have hBridge3 : q11EdgeS005G025082TAtanShifted.hi = N3.frac (749642652277430061489162316066724812703495591356448502819670825375877792873382718456816204546081432735837691917520923117732174169843578125987515141989382732717761159740362219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d262a1551526a36
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1000000000 < (2690266237 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G025082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (749642652277430061489162316066724812703495591356448502819670825375877792873382718456816204546081432735837691917520923117732174169843578125987515141989382732717761159740362219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2559124916074069499935547487914046395429280524919541005450012364148781800581574660487270359411045331762258997510743804655157713752975292646455880854955609287780084516280496661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082TAtanShifted.hi) = N3.frac (2559124916074069499935547487914046395429280524919541005450012364148781800581574660487270359411045331762258997510743804655157713752975292646455880854955609287780084516280496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (749642652275382995203351634095224997381060192612350714444534619862927977753803336839166910951102797242548079958884826314675183432273360646521262231517646044999950159674241557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2559124916076116566231890304166452047218483361513181594097405615444875176661316532081768963495956007635885530991438498083847682396725934654394290288363732227646980053865434603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082TAtanShifted.lo) = N3.frac (2559124916076116566231890304166452047218483361513181594097405615444875176661316532081768963495956007635885530991438498083847682396725934654394290288363732227646980053865434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G025082TAtanPositive.lo = N3.frac (2559124916074069499935547487914046395429280524919541005450012364148781800581574660487270359411045331762258997510743804655157713752975292646455880854955609287780084516280496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c67ae1b7a4d0a40
  have hBridge46 : q11EdgeS005G025082TAtanPositive.hi = N3.frac (2559124916076116566231890304166452047218483361513181594097405615444875176661316532081768963495956007635885530991438498083847682396725934654394290288363732227646980053865434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a4cc049da8e8ae1
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2559124916074069499935547487914046395429280524919541005450012364148781800581574660487270359411045331762258997510743804655157713752975292646455880854955609287780084516280496661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2559124916074069499935547487914046395429280524919541005450012364148781800581574660487270359411045331762258997510743804655157713752975292646455880854955609287780084516280496661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G025082TAtanShifted.hi) = q11EdgeS005G025082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2559124916076116566231890304166452047218483361513181594097405615444875176661316532081768963495956007635885530991438498083847682396725934654394290288363732227646980053865434603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2559124916076116566231890304166452047218483361513181594097405615444875176661316532081768963495956007635885530991438498083847682396725934654394290288363732227646980053865434603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G025082TAtanShifted.lo) = q11EdgeS005G025082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G025082TAtanValue_exact : atanI q11LiteralS005G025082T = q11EdgeS005G025082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G025082T q11EdgeS005G025082TAtanMagnitude q11EdgeS005G025082TAtanPositive q11EdgeS005G025082TAtanValue q11EdgeS005G025082TAtanMagnitude_exact q11EdgeS005G025082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G025082T = N3.frac (2690266237) (1000000000) := by simp only [q11LiteralS005G025082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082TAtanPositive.lo = N3.frac (2559124916074069499935547487914046395429280524919541005450012364148781800581574660487270359411045331762258997510743804655157713752975292646455880854955609287780084516280496661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c67ae1b7a4d0a40
  have hBridge3 : q11EdgeS005G025082TAtanPositive.hi = N3.frac (2559124916076116566231890304166452047218483361513181594097405615444875176661316532081768963495956007635885530991438498083847682396725934654394290288363732227646980053865434603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a4cc049da8e8ae1
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (2690266237 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G025082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt10 : (1335810732709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2559124916074069499935547487914046395429280524919541005450012364148781800581574660487270359411045331762258997510743804655157713752975292646455880854955609287780084516280496661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1439095477259569022043372545367793693068484827110122769963963637379652810985547269729920495834707442243542918686376760738949244834060042881414189850862448010422456737842855936 rfl
  have hInt11 : (2559124916074069499935547487914046395429280524919541005450012364148781800581574660487270359411045331762258997510743804655157713752975292646455880854955609287780084516280496661 : Int) * 1099511627776 < ((1335810732709 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 667331378921598271310115024540766361382924329518589422068534357990209287000860806337463808577011882883052662549708144955482059753217207548402717652901007989577543262157144063 rfl
  have hBridge12 : (rdn q11EdgeS005G025082TAtanPositive.lo) = N3.frac (1335810732709) 1099511627776 := root129_rdn_cert (1335810732709 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : ((1335810732711 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2559124916076116566231890304166452047218483361513181594097405615444875176661316532081768963495956007635885530991438498083847682396725934654394290288363732227646980053865434603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1583441816735679222096491250067891323127378344079590409696115325138117527771075977622436340794428812779732780514489857777185384240188462530516411300875869316188161206206332927 rfl
  have hInt15 : (2559124916076116566231890304166452047218483361513181594097405615444875176661316532081768963495956007635885530991438498083847682396725934654394290288363732227646980053865434603 : Int) * 1099511627776 ≤ (1335810732711 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 522985039445488071256996319840668731324030812549121782336382670231744570215332098444947963617290512346862800721595047917245920347088787899300496202887586683811838793793667072 rfl
  have hBridge16 : (rup q11EdgeS005G025082TAtanPositive.hi) = N3.frac (1335810732711) 1099511627776 := root129_rup_cert (1335810732711 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G025082TAtanValue.lo = N3.frac (1335810732709) (1099511627776) := by simp only [q11EdgeS005G025082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G025082TAtanValue.hi = N3.frac (1335810732711) (1099511627776) := by simp only [q11EdgeS005G025082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1335810732709 : Int) * 1099511627776 = (1335810732709 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G025082TAtanPositive.lo) = q11EdgeS005G025082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1335810732711 : Int) * 1099511627776 = (1335810732711 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G025082TAtanPositive.hi) = q11EdgeS005G025082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G025082T : QI := ⟨((1335810732709 : Rat) / 549755813888), ((1335810732711 : Rat) / 549755813888)⟩
theorem q11EdgeS005G025082T_exact : smul 2 (atanI q11LiteralS005G025082T) = q11EdgeS005G025082T := by
  exact q11TFromAtan082_exact q11LiteralS005G025082T q11EdgeS005G025082TAtanValue q11EdgeS005G025082T q11EdgeS005G025082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G025082TAtanValue.lo = N3.frac (1335810732709) (1099511627776) := by simp only [q11EdgeS005G025082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G025082TAtanValue.hi = N3.frac (1335810732711) (1099511627776) := by simp only [q11EdgeS005G025082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G025082T.lo = N3.frac (1335810732709) (549755813888) := by simp only [q11EdgeS005G025082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G025082T.hi = N3.frac (1335810732711) (549755813888) := by simp only [q11EdgeS005G025082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1335810732709 : Int) * (549755813888 : Int) = (1335810732709 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G025082TAtanValue.lo) = N3.frac (1335810732709) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1335810732709 : Int) * 549755813888 = (1335810732709 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G025082TAtanValue.lo) = q11EdgeS005G025082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1335810732711 : Int) * (549755813888 : Int) = (1335810732711 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G025082TAtanValue.hi) = N3.frac (1335810732711) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1335810732711 : Int) * 549755813888 = (1335810732711 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G025082TAtanValue.hi) = q11EdgeS005G025082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
