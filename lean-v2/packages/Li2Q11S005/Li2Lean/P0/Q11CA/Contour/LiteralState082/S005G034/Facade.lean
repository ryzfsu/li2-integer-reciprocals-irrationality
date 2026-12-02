/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.Edges08_08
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

def q11EdgeS005G034082PE : List EV := [q11EdgeS005G034082P00, q11EdgeS005G034082P01, q11EdgeS005G034082P02, q11EdgeS005G034082P03, q11EdgeS005G034082P04, q11EdgeS005G034082P05, q11EdgeS005G034082P06, q11EdgeS005G034082P07, q11EdgeS005G034082P08]
def q11EdgeS005G034082FE : List EV := [q11EdgeS005G034082F00, q11EdgeS005G034082F01, q11EdgeS005G034082F02, q11EdgeS005G034082F03, q11EdgeS005G034082F04]
theorem q11EdgeS005G034082PE_exact : q11PEdges q11EdgeS005G034082X q11EdgeS005G034082Y = q11EdgeS005G034082PE := by
  change [edge (q11EdgeS005G034082X - pinnedEdge 0) q11EdgeS005G034082Y, edge (q11EdgeS005G034082X - pinnedEdge 1) q11EdgeS005G034082Y, edge (q11EdgeS005G034082X - pinnedEdge 2) q11EdgeS005G034082Y, edge (q11EdgeS005G034082X - pinnedEdge 3) q11EdgeS005G034082Y, edge (q11EdgeS005G034082X - pinnedEdge 4) q11EdgeS005G034082Y, edge (q11EdgeS005G034082X - pinnedEdge 5) q11EdgeS005G034082Y, edge (q11EdgeS005G034082X - pinnedEdge 6) q11EdgeS005G034082Y, edge (q11EdgeS005G034082X - pinnedEdge 7) q11EdgeS005G034082Y, edge (q11EdgeS005G034082X - pinnedEdge 8) q11EdgeS005G034082Y] = q11EdgeS005G034082PE
  rw [q11EdgeS005G034082P00_exact, q11EdgeS005G034082P01_exact, q11EdgeS005G034082P02_exact, q11EdgeS005G034082P03_exact, q11EdgeS005G034082P04_exact, q11EdgeS005G034082P05_exact, q11EdgeS005G034082P06_exact, q11EdgeS005G034082P07_exact, q11EdgeS005G034082P08_exact]
  rfl
theorem q11EdgeS005G034082FE_exact : q11FEdges q11EdgeS005G034082X q11EdgeS005G034082Y = q11EdgeS005G034082FE := by
  change [edge (q11EdgeS005G034082X + frequencyEdge 0) q11EdgeS005G034082Y, edge (q11EdgeS005G034082X + frequencyEdge 1) q11EdgeS005G034082Y, edge (q11EdgeS005G034082X + frequencyEdge 2) q11EdgeS005G034082Y, edge (q11EdgeS005G034082X + frequencyEdge 3) q11EdgeS005G034082Y, edge (q11EdgeS005G034082X + frequencyEdge 4) q11EdgeS005G034082Y] = q11EdgeS005G034082FE
  rw [q11EdgeS005G034082F00_exact, q11EdgeS005G034082F01_exact, q11EdgeS005G034082F02_exact, q11EdgeS005G034082F03_exact, q11EdgeS005G034082F04_exact]
  rfl
def q11EdgeS005G034082W : QI := ⟨((-126920940388989627239370998816279807278243432198942007 : Rat) / 111156668320827935211147755520000000000000000000000000), ((-126920940342974448805102982352709852611948965705646653 : Rat) / 111156668320827935211147755520000000000000000000000000)⟩
def q11EdgeS005G034082D : QI := ⟨((26225712293382170579583950909815348879966163301 : Rat) / 11674300344669518528842595041280000000000000000), ((26225712317104431258344745972115653453177200229 : Rat) / 11674300344669518528842595041280000000000000000)⟩
theorem q11EdgeS005G034082WCore_exact : q11WIcore q11EdgeS005G034082X q11EdgeS005G034082PE q11EdgeS005G034082FE q11EdgeS005G034082E0 q11EdgeS005G034082E2 q11LiteralS005G034082FS48 = q11EdgeS005G034082W := by
  exact q11WICore082_exact q11EdgeS005G034082X q11EdgeS005G034082PE q11EdgeS005G034082FE q11EdgeS005G034082E0 q11EdgeS005G034082E2 q11LiteralS005G034082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G034082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G034082X = (Li2Lean.P0.Q11Data.N3.frac (-28681297924906899205631) (276060572069952724405000)) := by unfold q11EdgeS005G034082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G034082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (396644043577) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (396644043579) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G034082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (243789753199) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (243789753201) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G034082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (138262143705) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (276524287411) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G034082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (297920100193) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (148960050097) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G034082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (618548339179) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (309274169591) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G034082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (623387829447) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (311693914725) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G034082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (153052017911) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (306104035829) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G034082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (293275589507) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (586551179017) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G034082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (547711025637) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (68463878205) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G034082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-53795307769) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-215181231075) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G034082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-265907834443) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-531815668883) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G034082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (173732800743) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (86866400465) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G034082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1343668572107) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (335917143103) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G034082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1419684814153) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (354921203539) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G034082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (33342626159) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (66685252319) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G034082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (89528195255) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (44764097629) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G034082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-346627139175) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-43328392387) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G034082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0035 : ((396644043577 : Int) * (137438953472) - (68463878205) * (1099511627776)) * (1099511627776) = (-151066982063) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (396644043577) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (68463878205) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-151066982063) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((396644043579 : Int) * (1099511627776) - (547711025637) * (1099511627776)) * (549755813888) = (-75533491029) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (396644043579) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (547711025637) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-75533491029) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-151066982063) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-75533491029) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((33342626159 : Int) * (549755813888) - (44764097629) * (274877906944)) * (549755813888) = (21921154689) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (33342626159) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (44764097629) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (21921154689) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((66685252319 : Int) * (1099511627776) - (89528195255) * (549755813888)) * (1099511627776) = (43842309383) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (66685252319) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (89528195255) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (43842309383) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082E0.g q11EdgeS005G034082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (21921154689) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (43842309383) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-151066982063 : Int) * (549755813888) + (21921154689) * (1099511627776)) * (1099511627776) = (-107224672685) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-151066982063) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (21921154689) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-107224672685) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-75533491029 : Int) * (1099511627776) + (43842309383) * (549755813888)) * (1099511627776) = (-107224672675) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-75533491029) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (43842309383) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-107224672675) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082E0.g q11EdgeS005G034082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-107224672685) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-107224672675) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (18091905651176421746606080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((-28681297924906899205631 : Int) * (157148464642155793327314923)) * (18091905651176421746606080000000000000000000000000) = (-4507221932843368175793392933178006366042871931413) * (276060572069952724405000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (-28681297924906899205631) (276060572069952724405000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4507221932843368175793392933178006366042871931413) (18091905651176421746606080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (144735245209411373972848640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((-28681297924906899205631 : Int) * (1257187716482548928405104471)) * (144735245209411373972848640000000000000000000000000) = (-36057775443969373703900821963740097740515466476201) * (276060572069952724405000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (-28681297924906899205631) (276060572069952724405000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-36057775443969373703900821963740097740515466476201) (144735245209411373972848640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (276060572069952724405000) := by decide +kernel
      have hN3W0077 : (-28681297924906899205631 : Int) * 1 < (0 : Int) * (276060572069952724405000) := by decide +kernel
      have hN3W0078 : (Li2Lean.P0.Q11Data.N3.frac (-28681297924906899205631) (276060572069952724405000)) < (0 : Rat) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.lt hN3W0076 hN3W0075 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G034082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4507221932843368175793392933178006366042871931413) (18091905651176421746606080000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-36057775443969373703900821963740097740515466476201) (144735245209411373972848640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_neg (not_le_of_gt hN3W0078)]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-53795307769 : Int) * (549755813888) - (66685252319) * (137438953472)) * (549755813888) = (-281866483395) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-53795307769) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (66685252319) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-281866483395) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-215181231075 : Int) * (274877906944) - (33342626159) * (549755813888)) * (549755813888) = (-281866483393) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-215181231075) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (33342626159) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-281866483393) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F00.g q11EdgeS005G034082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-281866483395) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-281866483393) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (18091905651176421746606080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (18091905651176421746606080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((-4507221932843368175793392933178006366042871931413 : Int) * (549755813888) + (-281866483395) * (18091905651176421746606080000000000000000000000000)) * (18091905651176421746606080000000000000000000000000) = (-13783161713718756603997088201209961131362696150163) * (18091905651176421746606080000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (-4507221932843368175793392933178006366042871931413) (18091905651176421746606080000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-281866483395) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-13783161713718756603997088201209961131362696150163) (18091905651176421746606080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (144735245209411373972848640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (144735245209411373972848640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((-36057775443969373703900821963740097740515466476201 : Int) * (549755813888) + (-281866483393) * (144735245209411373972848640000000000000000000000000)) * (144735245209411373972848640000000000000000000000000) = (-110265293690445937374819323155990349510534997726201) * (144735245209411373972848640000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (-36057775443969373703900821963740097740515466476201) (144735245209411373972848640000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-281866483393) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-110265293690445937374819323155990349510534997726201) (144735245209411373972848640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G034082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F00.g q11EdgeS005G034082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13783161713718756603997088201209961131362696150163) (18091905651176421746606080000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-110265293690445937374819323155990349510534997726201) (144735245209411373972848640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (18091905651176421746606080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (18091905651176421746606080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((-13783161713718756603997088201209961131362696150163 : Int) * (2000000000000000000000) + (1693147180559945309417) * (18091905651176421746606080000000000000000000000000)) * (18091905651176421746606080000000000000000000000000) = (1532967808404193331276867432696353386244031529837) * (18091905651176421746606080000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (-13783161713718756603997088201209961131362696150163) (18091905651176421746606080000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1532967808404193331276867432696353386244031529837) (18091905651176421746606080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (144735245209411373972848640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (144735245209411373972848640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((-110265293690445937374819323155990349510534997726201 : Int) * (1000000000000000000000) + (846573590279972654709) * (144735245209411373972848640000000000000000000000000)) * (144735245209411373972848640000000000000000000000000) = (12263742486537662107444689537864872317305248033799) * (144735245209411373972848640000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (-110265293690445937374819323155990349510534997726201) (144735245209411373972848640000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12263742486537662107444689537864872317305248033799) (144735245209411373972848640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G034082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F00.g q11EdgeS005G034082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1532967808404193331276867432696353386244031529837) (18091905651176421746606080000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (12263742486537662107444689537864872317305248033799) (144735245209411373972848640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((396644043577 : Int) * (549755813888) - (243789753201) * (1099511627776)) * (1099511627776) = (-90935462825) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (396644043577) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (243789753201) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-90935462825) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((396644043579 : Int) * (549755813888) - (243789753199) * (1099511627776)) * (1099511627776) = (-90935462819) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (396644043579) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (243789753199) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-90935462819) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-90935462825) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-90935462819) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-90935462825)) * (4123168604160000000000) = (-25461929591) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-90935462825) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-25461929591) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-90935462819)) * (103079215104000000000000) = (-636548239733) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-90935462819) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-636548239733) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-25461929591) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (-636548239733) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0220 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((243789753199 : Int) * (549755813888) - (276524287411) * (549755813888)) * (137438953472) = (-8183633553) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (243789753199) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (276524287411) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-8183633553) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((243789753201 : Int) * (274877906944) - (138262143705) * (549755813888)) * (549755813888) = (-32734534209) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (243789753201) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (138262143705) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-32734534209) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8183633553) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-32734534209) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-8183633553)) * (1) = (0) * (1) * (137438953472) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-8183633553) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-32734534209)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-32734534209) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0270 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((138262143705 : Int) * (274877906944) - (148960050097) * (274877906944)) * (34359738368) = (-1337238299) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (138262143705) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (148960050097) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-1337238299) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((276524287411 : Int) * (549755813888) - (297920100193) * (549755813888)) * (274877906944) = (-10697906391) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (276524287411) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (297920100193) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-10697906391) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1337238299) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (-10697906391) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (515396075520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-1337238299)) * (515396075520000000000) = (-5760964677672983647) * (15000000000) * (34359738368) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1337238299) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (-5760964677672983647) (515396075520000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-10697906391)) * (1374389534720000000000) = (-15362572472358587641) * (15000000000) * (274877906944) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-10697906391) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-15362572472358587641) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5760964677672983647) (515396075520000000000)), (Li2Lean.P0.Q11Data.N3.frac (-15362572472358587641) (1374389534720000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((297920100193 : Int) * (549755813888) - (309274169591) * (549755813888)) * (274877906944) = (-5677034699) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (297920100193) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (309274169591) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-5677034699) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((148960050097 : Int) * (1099511627776) - (618548339179) * (274877906944)) * (1099511627776) = (-22708138791) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (148960050097) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (618548339179) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-22708138791) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5677034699) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-22708138791) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-5677034699)) * (103079215104000000000000) = (-1174800647302162021771) * (375000000000) * (274877906944) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5677034699) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-1174800647302162021771) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-22708138791)) * (137438953472000000000000) = (-1566400862724650804813) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-22708138791) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1566400862724650804813) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1174800647302162021771) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1566400862724650804813) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0377 : ((618548339179 : Int) * (549755813888) - (311693914725) * (1099511627776)) * (1099511627776) = (-4839490271) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (618548339179) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (311693914725) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-4839490271) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((309274169591 : Int) * (1099511627776) - (623387829447) * (549755813888)) * (1099511627776) = (-4839490265) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (309274169591) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (623387829447) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4839490265) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P04.g q11EdgeS005G034082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4839490271) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-4839490265) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-4839490271)) * (8246337208320000000000) = (-25248026472152849827) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-4839490271) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-25248026472152849827) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-4839490265)) * (1649267441664000000000) = (-5049605288170069361) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-4839490265) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-5049605288170069361) (1649267441664000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P04.g q11EdgeS005G034082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-25248026472152849827) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (-5049605288170069361) (1649267441664000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0429 : ((623387829447 : Int) * (549755813888) - (306104035829) * (1099511627776)) * (1099511627776) = (11179757789) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (623387829447) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (306104035829) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (11179757789) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((311693914725 : Int) * (274877906944) - (153052017911) * (549755813888)) * (549755813888) = (5589878903) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (311693914725) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (153052017911) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (5589878903) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P05.g q11EdgeS005G034082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11179757789) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (5589878903) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (11179757789)) * (103079215104000000000000) = (899016885791307474959) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (11179757789) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (899016885791307474959) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (5589878903)) * (51539607552000000000000) = (449508443579178700493) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5589878903) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (449508443579178700493) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P05.g q11EdgeS005G034082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (899016885791307474959) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (449508443579178700493) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0479 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((153052017911 : Int) * (1099511627776) - (586551179017) * (274877906944)) * (1099511627776) = (25656892627) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (153052017911) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (586551179017) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (25656892627) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((306104035829 : Int) * (549755813888) - (293275589507) * (549755813888)) * (274877906944) = (6414223161) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (306104035829) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (293275589507) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (6414223161) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P06.g q11EdgeS005G034082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25656892627) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6414223161) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (25656892627)) * (103079215104000000000000) = (2405333683755593107373) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (25656892627) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2405333683755593107373) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (6414223161)) * (8589934592000000000000) = (200444473779111925613) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (6414223161) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (200444473779111925613) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P06.g q11EdgeS005G034082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2405333683755593107373) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (200444473779111925613) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((293275589507 : Int) * (137438953472) - (68463878205) * (549755813888)) * (549755813888) = (19420076687) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (293275589507) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (68463878205) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (19420076687) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((586551179017 : Int) * (1099511627776) - (547711025637) * (1099511627776)) * (274877906944) = (9710038345) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (586551179017) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (547711025637) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (9710038345) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P07.g q11EdgeS005G034082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19420076687) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (9710038345) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (19420076687)) * (51539607552000000000000) = (1820632189386829923313) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (19420076687) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1820632189386829923313) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (9710038345)) * (5153960755200000000000) = (182063218966807992331) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (9710038345) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (182063218966807992331) (5153960755200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P07.g q11EdgeS005G034082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1820632189386829923313) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (182063218966807992331) (5153960755200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0574 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((-265907834443 : Int) * (549755813888) - (-215181231075) * (549755813888)) * (68719476736) = (-6340825421) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (-265907834443) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-215181231075) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-6340825421) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((-531815668883 : Int) * (137438953472) - (-53795307769) * (1099511627776)) * (1099511627776) = (-101453206731) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (-531815668883) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-53795307769) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-101453206731) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F01.g q11EdgeS005G034082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6340825421) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-101453206731) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (-6340825421)) * (12884901888000000000000) = (-925184389083840848011) * (187500000000) * (68719476736) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-6340825421) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (-925184389083840848011) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (-101453206731)) * (68719476736000000000000) = (-4934316741537302621407) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-101453206731) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4934316741537302621407) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F01.g q11EdgeS005G034082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-925184389083840848011) (12884901888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4934316741537302621407) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((173732800743 : Int) * (1099511627776) - (-531815668883) * (1099511627776)) * (549755813888) = (352774234813) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (173732800743) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-531815668883) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (352774234813) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((86866400465 : Int) * (549755813888) - (-265907834443) * (549755813888)) * (137438953472) = (88193558727) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (86866400465) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-265907834443) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (88193558727) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F02.g q11EdgeS005G034082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (352774234813) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (88193558727) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (352774234813)) * (164926744166400000000000) = (23003655589674704297353) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (352774234813) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (23003655589674704297353) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (88193558727)) * (13743895347200000000000) = (1916971299655787643129) * (300000000000) * (137438953472) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (88193558727) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1916971299655787643129) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F02.g q11EdgeS005G034082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23003655589674704297353) (164926744166400000000000)), (Li2Lean.P0.Q11Data.N3.frac (1916971299655787643129) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0663 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((1343668572107 : Int) * (549755813888) - (86866400465) * (1099511627776)) * (1099511627776) = (1169935771177) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (1343668572107) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (86866400465) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1169935771177) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((335917143103 : Int) * (1099511627776) - (173732800743) * (274877906944)) * (1099511627776) = (1169935771669) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (335917143103) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (173732800743) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1169935771669) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F03.g q11EdgeS005G034082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1169935771177) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1169935771669) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1169935771177)) * (549755813888000000000000) = (2607995771612971729253) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1169935771177) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2607995771612971729253) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1169935771669)) * (549755813888000000000000) = (2607995772709727595041) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1169935771669) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2607995772709727595041) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F03.g q11EdgeS005G034082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2607995771612971729253) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2607995772709727595041) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0707 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((1419684814153 : Int) * (274877906944) - (335917143103) * (549755813888)) * (549755813888) = (747850527947) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (1419684814153) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (335917143103) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (747850527947) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((354921203539 : Int) * (1099511627776) - (1343668572107) * (137438953472)) * (1099511627776) = (1495701056205) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (354921203539) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (1343668572107) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1495701056205) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F04.g q11EdgeS005G034082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (747850527947) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1495701056205) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (747850527947)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (747850527947) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1495701056205)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1495701056205) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F04.g q11EdgeS005G034082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (144735245209411373972848640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (144735245209411373972848640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((-107224672685 : Int) * (144735245209411373972848640000000000000000000000000) - (12263742486537662107444689537864872317305248033799) * (1099511627776)) * (144735245209411373972848640000000000000000000000000) = (-26378362924843771439410201039856621127119701158799) * (1099511627776) * (144735245209411373972848640000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (-107224672685) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (12263742486537662107444689537864872317305248033799) (144735245209411373972848640000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-26378362924843771439410201039856621127119701158799) (144735245209411373972848640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (18091905651176421746606080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (4522976412794105436651520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((-107224672675 : Int) * (18091905651176421746606080000000000000000000000000) - (1532967808404193331276867432696353386244031529837) * (1099511627776)) * (4522976412794105436651520000000000000000000000000) = (-824323840756978018606337455735909688075595284803) * (1099511627776) * (18091905651176421746606080000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (-107224672675) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1532967808404193331276867432696353386244031529837) (18091905651176421746606080000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-824323840756978018606337455735909688075595284803) (4522976412794105436651520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082E0.g q11EdgeS005G034082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G034082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F00.g q11EdgeS005G034082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-26378362924843771439410201039856621127119701158799) (144735245209411373972848640000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-824323840756978018606337455735909688075595284803) (4522976412794105436651520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (4123168604160000000000) + (-25461929591) * (1)) * (4123168604160000000000) = (-25461929591) * (1) * (4123168604160000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-25461929591) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-25461929591) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (103079215104000000000000) + (-636548239733) * (1)) * (103079215104000000000000) = (-636548239733) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-636548239733) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-636548239733) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-25461929591) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (-636548239733) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-25461929591 : Int) * (1) + (0) * (4123168604160000000000)) * (4123168604160000000000) = (-25461929591) * (4123168604160000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-25461929591) (4123168604160000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-25461929591) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-636548239733 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (-636548239733) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-636548239733) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-636548239733) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-25461929591) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (-636548239733) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (515396075520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-25461929591 : Int) * (515396075520000000000) + (-5760964677672983647) * (4123168604160000000000)) * (4123168604160000000000) = (-46087717446845798767) * (4123168604160000000000) * (515396075520000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-25461929591) (4123168604160000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-5760964677672983647) (515396075520000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-46087717446845798767) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-636548239733 : Int) * (1374389534720000000000) + (-15362572472358587641) * (103079215104000000000000)) * (12884901888000000000000) = (-144024117007930289101) * (103079215104000000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-636548239733) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-15362572472358587641) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-144024117007930289101) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-46087717446845798767) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (-144024117007930289101) (12884901888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-46087717446845798767 : Int) * (103079215104000000000000) + (-1174800647302162021771) * (4123168604160000000000)) * (51539607552000000000000) = (-1163496791736653495473) * (4123168604160000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-46087717446845798767) (4123168604160000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1174800647302162021771) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1163496791736653495473) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-144024117007930289101 : Int) * (137438953472000000000000) + (-1566400862724650804813) * (12884901888000000000000)) * (412316860416000000000000) = (-9307974332427721665671) * (12884901888000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-144024117007930289101) (12884901888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1566400862724650804813) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9307974332427721665671) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1163496791736653495473) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-9307974332427721665671) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-1163496791736653495473 : Int) * (8246337208320000000000) + (-25248026472152849827) * (51539607552000000000000)) * (206158430208000000000000) = (-5285187828750435227567) * (51539607552000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-1163496791736653495473) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-25248026472152849827) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5285187828750435227567) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (1649267441664000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-9307974332427721665671 : Int) * (1649267441664000000000) + (-5049605288170069361) * (412316860416000000000000)) * (412316860416000000000000) = (-10570375654470239005921) * (412316860416000000000000) * (1649267441664000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-9307974332427721665671) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-5049605288170069361) (1649267441664000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-10570375654470239005921) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P04.g q11EdgeS005G034082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5285187828750435227567) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-10570375654470239005921) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-5285187828750435227567 : Int) * (103079215104000000000000) + (899016885791307474959) * (206158430208000000000000)) * (206158430208000000000000) = (-3487154057167820277649) * (206158430208000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-5285187828750435227567) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (899016885791307474959) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3487154057167820277649) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-10570375654470239005921 : Int) * (51539607552000000000000) + (449508443579178700493) * (412316860416000000000000)) * (137438953472000000000000) = (-2324769368612269800659) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-10570375654470239005921) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (449508443579178700493) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2324769368612269800659) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P04.g q11EdgeS005G034082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P05.g q11EdgeS005G034082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3487154057167820277649) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2324769368612269800659) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-3487154057167820277649 : Int) * (103079215104000000000000) + (2405333683755593107373) * (206158430208000000000000)) * (68719476736000000000000) = (441171103447788645699) * (206158430208000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-3487154057167820277649) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2405333683755593107373) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (441171103447788645699) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-2324769368612269800659 : Int) * (8589934592000000000000) + (200444473779111925613) * (137438953472000000000000)) * (137438953472000000000000) = (882342211853521009149) * (137438953472000000000000) * (8589934592000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-2324769368612269800659) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (200444473779111925613) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (882342211853521009149) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P04.g q11EdgeS005G034082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P05.g q11EdgeS005G034082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P06.g q11EdgeS005G034082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (441171103447788645699) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (882342211853521009149) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((441171103447788645699 : Int) * (51539607552000000000000) + (1820632189386829923313) * (68719476736000000000000)) * (206158430208000000000000) = (8606042067890685630349) * (68719476736000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (441171103447788645699) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1820632189386829923313) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8606042067890685630349) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((882342211853521009149 : Int) * (5153960755200000000000) + (182063218966807992331) * (137438953472000000000000)) * (412316860416000000000000) = (17212084152905202413927) * (137438953472000000000000) * (5153960755200000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (882342211853521009149) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (182063218966807992331) (5153960755200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17212084152905202413927) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P04.g q11EdgeS005G034082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P05.g q11EdgeS005G034082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P06.g q11EdgeS005G034082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P07.g q11EdgeS005G034082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8606042067890685630349) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17212084152905202413927) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (8606042067890685630349)) * (103079215104000000000000) = (8606042067890685630349) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (8606042067890685630349) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8606042067890685630349) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (17212084152905202413927)) * (206158430208000000000000) = (17212084152905202413927) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17212084152905202413927) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17212084152905202413927) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P04.g q11EdgeS005G034082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P05.g q11EdgeS005G034082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P06.g q11EdgeS005G034082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P07.g q11EdgeS005G034082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8606042067890685630349) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17212084152905202413927) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (144735245209411373972848640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (13894583540103491901393469440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-26378362924843771439410201039856621127119701158799 : Int) * (206158430208000000000000) - (17212084152905202413927) * (144735245209411373972848640000000000000000000000000)) * (13894583540103491901393469440000000000000000000000000) = (-3692376014068004455485213745821395824685042824916579) * (144735245209411373972848640000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-26378362924843771439410201039856621127119701158799) (144735245209411373972848640000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17212084152905202413927) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3692376014068004455485213745821395824685042824916579) (13894583540103491901393469440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (4522976412794105436651520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (6947291770051745950696734720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-824323840756978018606337455735909688075595284803 : Int) * (103079215104000000000000) - (8606042067890685630349) * (4522976412794105436651520000000000000000000000000)) * (6947291770051745950696734720000000000000000000000000) = (-1846188005467166868800847742946465020378095070348033) * (4522976412794105436651520000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-824323840756978018606337455735909688075595284803) (4522976412794105436651520000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (8606042067890685630349) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1846188005467166868800847742946465020378095070348033) (6947291770051745950696734720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082E0.g q11EdgeS005G034082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G034082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F00.g q11EdgeS005G034082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P04.g q11EdgeS005G034082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P05.g q11EdgeS005G034082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P06.g q11EdgeS005G034082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P07.g q11EdgeS005G034082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3692376014068004455485213745821395824685042824916579) (13894583540103491901393469440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1846188005467166868800847742946465020378095070348033) (6947291770051745950696734720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (12884901888000000000000) + (-925184389083840848011) * (1)) * (12884901888000000000000) = (-925184389083840848011) * (1) * (12884901888000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-925184389083840848011) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-925184389083840848011) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (68719476736000000000000) + (-4934316741537302621407) * (1)) * (68719476736000000000000) = (-4934316741537302621407) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-4934316741537302621407) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4934316741537302621407) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F01.g q11EdgeS005G034082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-925184389083840848011) (12884901888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4934316741537302621407) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((-925184389083840848011 : Int) * (164926744166400000000000) + (23003655589674704297353) * (12884901888000000000000)) * (824633720832000000000000) = (55806477047007707214061) * (12884901888000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (-925184389083840848011) (12884901888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (23003655589674704297353) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (55806477047007707214061) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((-4934316741537302621407 : Int) * (13743895347200000000000) + (1916971299655787643129) * (68719476736000000000000)) * (34359738368000000000000) = (2325269878370817797119) * (68719476736000000000000) * (13743895347200000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (-4934316741537302621407) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1916971299655787643129) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2325269878370817797119) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F01.g q11EdgeS005G034082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F02.g q11EdgeS005G034082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (55806477047007707214061) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2325269878370817797119) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((55806477047007707214061 : Int) * (549755813888000000000000) + (2607995771612971729253) * (824633720832000000000000)) * (1649267441664000000000000) = (119436941408854329615881) * (824633720832000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (55806477047007707214061) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2607995771612971729253) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (119436941408854329615881) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((2325269878370817797119 : Int) * (549755813888000000000000) + (2607995772709727595041) * (34359738368000000000000)) * (109951162777600000000000) = (7962462765328562469789) * (34359738368000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (2325269878370817797119) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2607995772709727595041) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7962462765328562469789) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F01.g q11EdgeS005G034082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F02.g q11EdgeS005G034082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F03.g q11EdgeS005G034082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (119436941408854329615881) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7962462765328562469789) (109951162777600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((119436941408854329615881 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (119436941408854329615881) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (119436941408854329615881) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (119436941408854329615881) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((7962462765328562469789 : Int) * (1) + (0) * (109951162777600000000000)) * (109951162777600000000000) = (7962462765328562469789) * (109951162777600000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (7962462765328562469789) (109951162777600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (7962462765328562469789) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F01.g q11EdgeS005G034082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F02.g q11EdgeS005G034082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F03.g q11EdgeS005G034082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F04.g q11EdgeS005G034082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (119436941408854329615881) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7962462765328562469789) (109951162777600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (13894583540103491901393469440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (111156668320827935211147755520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-3692376014068004455485213745821395824685042824916579 : Int) * (109951162777600000000000) - (7962462765328562469789) * (13894583540103491901393469440000000000000000000000000)) * (111156668320827935211147755520000000000000000000000000) = (-37588771391654023510419016530408969535104408761442007) * (13894583540103491901393469440000000000000000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-3692376014068004455485213745821395824685042824916579) (13894583540103491901393469440000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (7962462765328562469789) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-37588771391654023510419016530408969535104408761442007) (111156668320827935211147755520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (6947291770051745950696734720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (37052222773609311737049251840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-1846188005467166868800847742946465020378095070348033 : Int) * (1649267441664000000000000) - (119436941408854329615881) * (6947291770051745950696734720000000000000000000000000)) * (37052222773609311737049251840000000000000000000000000) = (-12529590453931477820501198418952008844382702110215551) * (6947291770051745950696734720000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-1846188005467166868800847742946465020378095070348033) (6947291770051745950696734720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (119436941408854329615881) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-12529590453931477820501198418952008844382702110215551) (37052222773609311737049251840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082E0.g q11EdgeS005G034082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G034082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F00.g q11EdgeS005G034082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P04.g q11EdgeS005G034082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P05.g q11EdgeS005G034082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P06.g q11EdgeS005G034082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P07.g q11EdgeS005G034082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F01.g q11EdgeS005G034082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F02.g q11EdgeS005G034082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F03.g q11EdgeS005G034082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F04.g q11EdgeS005G034082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-37588771391654023510419016530408969535104408761442007) (111156668320827935211147755520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-12529590453931477820501198418952008844382702110215551) (37052222773609311737049251840000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (137438953472) - (-43328392387) * (51539607552000000000000)) * (51539607552000000000000) = (20710160715550458314171) * (51539607552000000000000) * (137438953472) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-43328392387) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (20710160715550458314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-346627139175) * (103079215104000000000000)) * (103079215104000000000000) = (41420321438591719454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-346627139175) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (41420321438591719454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G034082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20710160715550458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41420321438591719454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (20710160715550458314171)) * (25769803776000000000000) = (20710160715550458314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20710160715550458314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20710160715550458314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (41420321438591719454039)) * (51539607552000000000000) = (41420321438591719454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (41420321438591719454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41420321438591719454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G034082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20710160715550458314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41420321438591719454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (111156668320827935211147755520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (111156668320827935211147755520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-37588771391654023510419016530408969535104408761442007 : Int) * (51539607552000000000000) - (41420321438591719454039) * (111156668320827935211147755520000000000000000000000000)) * (111156668320827935211147755520000000000000000000000000) = (-126920940388989627239370998816279807278243432198942007) * (111156668320827935211147755520000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-37588771391654023510419016530408969535104408761442007) (111156668320827935211147755520000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (41420321438591719454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-126920940388989627239370998816279807278243432198942007) (111156668320827935211147755520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (37052222773609311737049251840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (111156668320827935211147755520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-12529590453931477820501198418952008844382702110215551 : Int) * (25769803776000000000000) - (20710160715550458314171) * (37052222773609311737049251840000000000000000000000000)) * (111156668320827935211147755520000000000000000000000000) = (-126920940342974448805102982352709852611948965705646653) * (37052222773609311737049251840000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-12529590453931477820501198418952008844382702110215551) (37052222773609311737049251840000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20710160715550458314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-126920940342974448805102982352709852611948965705646653) (111156668320827935211147755520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082E0.g q11EdgeS005G034082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G034082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F00.g q11EdgeS005G034082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P04.g q11EdgeS005G034082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P05.g q11EdgeS005G034082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P06.g q11EdgeS005G034082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P07.g q11EdgeS005G034082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F01.g q11EdgeS005G034082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F02.g q11EdgeS005G034082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F03.g q11EdgeS005G034082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F04.g q11EdgeS005G034082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G034082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-126920940388989627239370998816279807278243432198942007) (111156668320827935211147755520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-126920940342974448805102982352709852611948965705646653) (111156668320827935211147755520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G034082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-126920940388989627239370998816279807278243432198942007) (111156668320827935211147755520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-126920940342974448805102982352709852611948965705646653) (111156668320827935211147755520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G034082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082E0.g q11EdgeS005G034082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G034082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F00.g q11EdgeS005G034082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P04.g q11EdgeS005G034082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P05.g q11EdgeS005G034082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P06.g q11EdgeS005G034082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P07.g q11EdgeS005G034082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F01.g q11EdgeS005G034082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F02.g q11EdgeS005G034082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F03.g q11EdgeS005G034082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F04.g q11EdgeS005G034082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G034082FS48.v))) q11EdgeS005G034082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082E0.g q11EdgeS005G034082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G034082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F00.g q11EdgeS005G034082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P00.g q11EdgeS005G034082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P01.g q11EdgeS005G034082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P02.g q11EdgeS005G034082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P03.g q11EdgeS005G034082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P04.g q11EdgeS005G034082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P05.g q11EdgeS005G034082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P06.g q11EdgeS005G034082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082P07.g q11EdgeS005G034082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F01.g q11EdgeS005G034082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F02.g q11EdgeS005G034082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F03.g q11EdgeS005G034082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G034082F04.g q11EdgeS005G034082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G034082FS48.v))) = q11EdgeS005G034082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G034082DCore_exact : q11DIcore q11EdgeS005G034082Xp q11EdgeS005G034082Yp q11EdgeS005G034082PE q11EdgeS005G034082FE q11EdgeS005G034082E0 q11EdgeS005G034082E2 q11LiteralS005G034082FS48 = q11EdgeS005G034082D := by
  refine q11DICore082_exact q11EdgeS005G034082Xp q11EdgeS005G034082Yp q11EdgeS005G034082PE q11EdgeS005G034082FE q11EdgeS005G034082E0 q11EdgeS005G034082E2 q11LiteralS005G034082FS48 q11EdgeGlobals082L11 q11EdgeS005G034082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G034082Xp = N3.frac (-18823958542980600000) (55212114413990544881) := by simp only [q11EdgeS005G034082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G034082Yp = N3.frac (-12185574200803834777749) (11042422882798108976200) := by simp only [q11EdgeS005G034082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G034082FS48.c0 = N3.frac (383058894991417264278984833909021440750829337443318563522632644392986373410951903661837538451337953038440203856317458679648686427839485745672225747895946331003048854087716366840578209506433701094296271819012677378477361664669654535855129070545700353559201456759244618723950371052479624047415419468269191974002540593626827168650043075029088680143519699629211641560717538452020982214452810848780691079862411907253340895073758190269006024273560869471715440008140287656211492847477585721537825918420120645896614072559713477474908554121345917905313974040220218403845433093769169896942846383720572027054939817050516404649698601812544122358177471590693280957114148863428405264788336478395145885590853653624649976429555283313239233563993655825558735343196406557323257550039486090814956337510898943736832994383793703153020082188410624650801176873784750332221041899423763702786500340407907791707611566111341635911883155886570274765077564895305925013020509441) (414619960288157469792768266899873941425897040731533529399504527114930930128212691605320371738018319439656665266613252629568298981753940275459474573603533546578519498347890923084436852017266330185351527493713999870700815894847088332899206053382417976759498301632570042461157144148142401169112677422172813930656152256427619881330723905039952399501832079338241455824302631872002896592268616294241449214098832623680913249767703928404371526973727253856569904200073824240050550454825123629254923201459556468798915693149740175000934297965999129722657213945021217605848812169489894030162292835285708692436359656275891307286145577201131748868208413839822334087757422479633604666472885976507439693699874761792559782048181860598396665062072618654498614358774123025425615408367954401081262845101830729110583207406594330074451309839393362247446424385512816222330521258424236832467192824554869574524750106075088007883575604341133024337737711583305925013020509441) := by simp only [q11LiteralS005G034082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G034082FS48.c1 = N3.frac (-18046861640977129300665947385682298039641570389625458977046751973020841817041955232476888611863213355192042648631792326899373862368819459511632685717829243448250900441025813687512677187570819873782232262736594808375403033060675498377729479371427576014030365952087165873160712137148891220061318338072135371972048893139678239395321608449475391229698690884731500782994996108169243062953579551137860883062591833201656583710502032669823286767778235110492396163291734383898565078901715036175441243538579906609471547144492775558035937387886226922868509429911545076228929036194038253692882471123142851806301149296719525339080255557838047023950636180087731138744926898006249033142944791074559128562439122518503869280084338543741371721516353998182012005661849312284628730383344750639463210036223567168016792400547781525507156887593911121226538850294682757249214238366245025254585199698323177629411210181792784372126022719197828876090839215085024705404698635368655997107794721521) (22892044685753966350382770618696699606880799646252266596680812169407569528101408419618702759268040881382416971543468751383172287777368617698491124244098796336609521109010245676229301644258512128219721719586008235905429815928703773243112614242120379420575562076498139882412012549513423525238115668658880283730285283280606804130066389157645975249530691917346887301501163078462794905515382570503498989102967736805454627233965042964334194842037485499051211995224738053812167295038509701659551861703663886368813893329223857041574268738021796773173328204709563611157657138017883393594984903893014430637800151981271903827233813796347499935315677564501504753216138359515608662771867079555184420043581291278872550554221274841984195553137590581451403192785080220978213590945846792184299176910720640627643844128938381041768855826349171064763922827380273539941978475890970959808981169218988127197755890117519784685689107678251819480644478780520076617929184971050655997107794721521) := by simp only [q11LiteralS005G034082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G034082FS48.s0 = N3.frac (-158668189746110227700955110761476679280408249469059915281918224109506624562554867927933457346718389477680197497723939351770129278860643529249191544917019456554656284299537499930616773614980346876737548615329649530183480197797408491290477400065373930048795178652379771339859135379495298361368908302940401984765083590994046529622513174279800392354038596055544000967855094281548059421153644762920480931088564478206860285408629381692757678227316644248287678080104846027978280871576945186299750016678024593571460828370930080356470136352493214726185016165977375728613907162281960506528442201873576136112968156646144990888594300824633726187921309496445375439423298291017706155598029231611251011118578405638494325746899887820820457330929682670472024575499544067615147251720355413280478803800700778543113984842544358297038093720430580615091377801595910301130362660752419465253612805530155191253461070714852508537395721724320189310823279698798380896000000000) (414619960288157469792768266899873941425897040731533529399504527114930930128212691605320371738018319439656665266613252629568298981753940275459474573603533546578519498347890923084436852017266330185351527493713999870700815894847088332899206053382417976759498301632570042461157144148142401169112677422172813930656152256427619881330723905039952399501832079338241455824302631872002896592268616294241449214098832623680913249767703928404371526973727253856569904200073824240050550454825123629254923201459556468798915693149740175000934297965999129722657213945021217605848812169489894030162292835285708692436359656275891307286145577201131748868208413839822334087757422479633604666472885976507439693699874761792559782048181860598396665062072618654498614358774123025425615408367954401081262845101830729110583207406594330074451309839393362247446424385512816222330521258424236832467192824554869574524750106075088007883575604341133024337737711583305925013020509441) := by simp only [q11LiteralS005G034082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G034082FS48.s1 = N3.frac (14083909074045624773730787898158053463492549195082007449408598600758173947694205849201659470118316902742777271701403663831731613581431681464311124828430318360422775262667380023067177892618722944574604683343597815457340958835529643993714330285744675235885642466617569923091620635524940741018061608063892045498447322284406932126907864844268568156926755921553491709897992143864260404705860925743986597803188595871352709754792966556050567857534863186449631586272516825170361559131414063750190511390166472665354714014369187065988889242203074535070941448035163665670592174112910821886405986787255778571186230109190930072758609060649761447254231437460524169801606189122647827899699099298056348801582409999641526631205908406961106973494085369309000197323441399905293437118487507720863245536217131845027908336799328514492939377137235495859980918676956098796003910674281488076827612615207615046362162064451610741809989103479571035370201397231193448843264358180946430738000000000) (22892044685753966350382770618696699606880799646252266596680812169407569528101408419618702759268040881382416971543468751383172287777368617698491124244098796336609521109010245676229301644258512128219721719586008235905429815928703773243112614242120379420575562076498139882412012549513423525238115668658880283730285283280606804130066389157645975249530691917346887301501163078462794905515382570503498989102967736805454627233965042964334194842037485499051211995224738053812167295038509701659551861703663886368813893329223857041574268738021796773173328204709563611157657138017883393594984903893014430637800151981271903827233813796347499935315677564501504753216138359515608662771867079555184420043581291278872550554221274841984195553137590581451403192785080220978213590945846792184299176910720640627643844128938381041768855826349171064763922827380273539941978475890970959808981169218988127197755890117519784685689107678251819480644478780520076617929184971050655997107794721521) := by simp only [q11LiteralS005G034082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G034082FS48.v.lo = N3.frac (-346627139175) (1099511627776) := by simp only [q11LiteralS005G034082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G034082FS48.v.hi = N3.frac (-43328392387) (137438953472) := by simp only [q11LiteralS005G034082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G034082FS48.d.lo = N3.frac (41182630179) (1099511627776) := by simp only [q11LiteralS005G034082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G034082FS48.d.hi = N3.frac (41182631019) (1099511627776) := by simp only [q11LiteralS005G034082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G034082P00.g.lo = N3.frac (396644043577) (1099511627776) := by simp only [q11EdgeS005G034082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G034082P00.g.hi = N3.frac (396644043579) (1099511627776) := by simp only [q11EdgeS005G034082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G034082P00.l.lo = N3.frac (-1672311784931) (2199023255552) := by simp only [q11EdgeS005G034082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G034082P00.l.hi = N3.frac (-1672311784929) (2199023255552) := by simp only [q11EdgeS005G034082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G034082P00.a.lo = N3.frac (-472154593699) (549755813888) := by simp only [q11EdgeS005G034082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G034082P00.a.hi = N3.frac (-236077296849) (274877906944) := by simp only [q11EdgeS005G034082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G034082PE.getD 0 dflt).g.lo = q11EdgeS005G034082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G034082PE.getD 0 dflt).g.lo = N3.frac (396644043577) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G034082PE.getD 0 dflt).g.hi = q11EdgeS005G034082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G034082PE.getD 0 dflt).g.hi = N3.frac (396644043579) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G034082PE.getD 0 dflt).l.lo = q11EdgeS005G034082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G034082PE.getD 0 dflt).l.lo = N3.frac (-1672311784931) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G034082PE.getD 0 dflt).l.hi = q11EdgeS005G034082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G034082PE.getD 0 dflt).l.hi = N3.frac (-1672311784929) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G034082PE.getD 0 dflt).a.lo = q11EdgeS005G034082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G034082PE.getD 0 dflt).a.lo = N3.frac (-472154593699) (549755813888) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G034082PE.getD 0 dflt).a.hi = q11EdgeS005G034082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G034082PE.getD 0 dflt).a.hi = N3.frac (-236077296849) (274877906944) := hBridge33.trans hBridge22
  have hInt35 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-18823958542980600000 : Int) * 1 < (0 : Int) * 55212114413990544881 := by decide +kernel
  have hBridge38 : q11EdgeS005G034082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-18823958542980600000 : Int) * (-1672311784929 : Int) * (1897073806008796760936921694208 : Int) = (491867620475646646090927771875 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) = N3.frac (491867620475646646090927771875) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-18823958542980600000 : Int) * (-1672311784931 : Int) * (1897073806008796760936921694208 : Int) = (491867620476234894795395915625 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) = N3.frac (491867620476234894795395915625) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (11042422882798108976200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-12185574200803834777749 : Int) * 1 < (0 : Int) * 11042422882798108976200 := by decide +kernel
  have hBridge52 : q11EdgeS005G034082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-12185574200803834777749 : Int) * (-236077296849 : Int) * (3035318089614074817499074710732800 : Int) = (2876737417878682837244200613012901 : Int) * 11042422882798108976200 * 274877906944 := by decide +kernel
  have hBridge57 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi) = N3.frac (2876737417878682837244200613012901) (3035318089614074817499074710732800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-12185574200803834777749 : Int) * (-472154593699 : Int) * (6070636179228149634998149421465600 : Int) = (5753474835769551248689205060803551 : Int) * 11042422882798108976200 * 549755813888 := by decide +kernel
  have hBridge62 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo) = N3.frac (5753474835769551248689205060803551) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((491867620475646646090927771875 : Int) * 3035318089614074817499074710732800 + (2876737417878682837244200613012901 : Int) * 1897073806008796760936921694208) * (3035318089614074817499074710732800 : Int) = (3663725610639717470989685048012901 : Int) * 1897073806008796760936921694208 * 3035318089614074817499074710732800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) = N3.frac (3663725610639717470989685048012901) (3035318089614074817499074710732800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (466972013786780741153703801651200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((491867620476234894795395915625 : Int) * 6070636179228149634998149421465600 + (5753474835769551248689205060803551 : Int) * 1897073806008796760936921694208) * (466972013786780741153703801651200 : Int) = (563650093945654070156497845446427 : Int) * 1897073806008796760936921694208 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) = N3.frac (563650093945654070156497845446427) (466972013786780741153703801651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G034082P01.g.lo = N3.frac (243789753199) (549755813888) := by simp only [q11EdgeS005G034082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G034082P01.g.hi = N3.frac (243789753201) (549755813888) := by simp only [q11EdgeS005G034082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G034082P01.l.lo = N3.frac (-1243920254419) (2199023255552) := by simp only [q11EdgeS005G034082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G034082P01.l.hi = N3.frac (-1243920254407) (2199023255552) := by simp only [q11EdgeS005G034082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G034082P01.a.lo = N3.frac (-1102946750943) (1099511627776) := by simp only [q11EdgeS005G034082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G034082P01.a.hi = N3.frac (-1102946750941) (1099511627776) := by simp only [q11EdgeS005G034082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G034082PE.getD 1 dflt).g.lo = q11EdgeS005G034082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G034082PE.getD 1 dflt).g.lo = N3.frac (243789753199) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G034082PE.getD 1 dflt).g.hi = q11EdgeS005G034082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G034082PE.getD 1 dflt).g.hi = N3.frac (243789753201) (549755813888) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G034082PE.getD 1 dflt).l.lo = q11EdgeS005G034082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G034082PE.getD 1 dflt).l.lo = N3.frac (-1243920254419) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G034082PE.getD 1 dflt).l.hi = q11EdgeS005G034082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G034082PE.getD 1 dflt).l.hi = N3.frac (-1243920254407) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G034082PE.getD 1 dflt).a.lo = q11EdgeS005G034082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G034082PE.getD 1 dflt).a.lo = N3.frac (-1102946750943) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G034082PE.getD 1 dflt).a.hi = q11EdgeS005G034082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G034082PE.getD 1 dflt).a.hi = N3.frac (-1102946750941) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-18823958542980600000 : Int) * (-1243920254407 : Int) * (1897073806008796760936921694208 : Int) = (365867239058300765563523503125 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) = N3.frac (365867239058300765563523503125) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-18823958542980600000 : Int) * (-1243920254419 : Int) * (1897073806008796760936921694208 : Int) = (365867239061830257790332365625 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) = N3.frac (365867239061830257790332365625) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-12185574200803834777749 : Int) * (-1102946750941 : Int) * (12141272358456299269996298842931200 : Int) = (13440039473127062278611640391611809 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi) = N3.frac (13440039473127062278611640391611809) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-12185574200803834777749 : Int) * (-1102946750943 : Int) * (12141272358456299269996298842931200 : Int) = (13440039473151433427013248061167307 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo) = N3.frac (13440039473151433427013248061167307) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((365867239058300765563523503125 : Int) * 12141272358456299269996298842931200 + (13440039473127062278611640391611809 : Int) * 1897073806008796760936921694208) * (12141272358456299269996298842931200 : Int) = (15781589803100187178218190811611809 : Int) * 1897073806008796760936921694208 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) = N3.frac (15781589803100187178218190811611809) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((365867239061830257790332365625 : Int) * 12141272358456299269996298842931200 + (13440039473151433427013248061167307 : Int) * 1897073806008796760936921694208) * (12141272358456299269996298842931200 : Int) = (15781589803147147076871375201167307 : Int) * 1897073806008796760936921694208 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) = N3.frac (15781589803147147076871375201167307) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G034082P02.g.lo = N3.frac (138262143705) (274877906944) := by simp only [q11EdgeS005G034082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G034082P02.g.hi = N3.frac (276524287411) (549755813888) := by simp only [q11EdgeS005G034082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G034082P02.l.lo = N3.frac (-429356956201) (1099511627776) := by simp only [q11EdgeS005G034082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G034082P02.l.hi = N3.frac (-53669619525) (137438953472) := by simp only [q11EdgeS005G034082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G034082P02.a.lo = N3.frac (-1212325726635) (1099511627776) := by simp only [q11EdgeS005G034082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G034082P02.a.hi = N3.frac (-1212325726633) (1099511627776) := by simp only [q11EdgeS005G034082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G034082PE.getD 2 dflt).g.lo = q11EdgeS005G034082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G034082PE.getD 2 dflt).g.lo = N3.frac (138262143705) (274877906944) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G034082PE.getD 2 dflt).g.hi = q11EdgeS005G034082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G034082PE.getD 2 dflt).g.hi = N3.frac (276524287411) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G034082PE.getD 2 dflt).l.lo = q11EdgeS005G034082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G034082PE.getD 2 dflt).l.lo = N3.frac (-429356956201) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G034082PE.getD 2 dflt).l.hi = q11EdgeS005G034082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G034082PE.getD 2 dflt).l.hi = N3.frac (-53669619525) (137438953472) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G034082PE.getD 2 dflt).a.lo = q11EdgeS005G034082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G034082PE.getD 2 dflt).a.lo = N3.frac (-1212325726635) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G034082PE.getD 2 dflt).a.hi = q11EdgeS005G034082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G034082PE.getD 2 dflt).a.hi = N3.frac (-1212325726633) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (118567112875549797558557605888 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-18823958542980600000 : Int) * (-53669619525 : Int) * (118567112875549797558557605888 : Int) = (15785542077439721272753359375 : Int) * 55212114413990544881 * 137438953472 := by decide +kernel
  have hBridge143 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) = N3.frac (15785542077439721272753359375) (118567112875549797558557605888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (948536903004398380468460847104 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-18823958542980600000 : Int) * (-429356956201 : Int) * (948536903004398380468460847104 : Int) = (126284336619811894534260946875 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) = N3.frac (126284336619811894534260946875) (948536903004398380468460847104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-12185574200803834777749 : Int) * (-1212325726633 : Int) * (12141272358456299269996298842931200 : Int) = (14772885097429847249627432485089117 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi) = N3.frac (14772885097429847249627432485089117) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (2428254471691259853999259768586240 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-12185574200803834777749 : Int) * (-1212325726635 : Int) * (2428254471691259853999259768586240 : Int) = (2954577019490843679605808030928923 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo) = N3.frac (2954577019490843679605808030928923) (2428254471691259853999259768586240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (118567112875549797558557605888 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((15785542077439721272753359375 : Int) * 12141272358456299269996298842931200 + (14772885097429847249627432485089117 : Int) * 118567112875549797558557605888) * (12141272358456299269996298842931200 : Int) = (16389324606159674707957376485089117 : Int) * 118567112875549797558557605888 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) = N3.frac (16389324606159674707957376485089117) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (948536903004398380468460847104 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (2428254471691259853999259768586240 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (2428254471691259853999259768586240 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((126284336619811894534260946875 : Int) * 2428254471691259853999259768586240 + (2954577019490843679605808030928923 : Int) * 948536903004398380468460847104) * (2428254471691259853999259768586240 : Int) = (3277864921237562129613516054928923 : Int) * 948536903004398380468460847104 * 2428254471691259853999259768586240 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) = N3.frac (3277864921237562129613516054928923) (2428254471691259853999259768586240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G034082P03.g.lo = N3.frac (297920100193) (549755813888) := by simp only [q11EdgeS005G034082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G034082P03.g.hi = N3.frac (148960050097) (274877906944) := by simp only [q11EdgeS005G034082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G034082P03.l.lo = N3.frac (-517569002843) (2199023255552) := by simp only [q11EdgeS005G034082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G034082P03.l.hi = N3.frac (-64696125355) (274877906944) := by simp only [q11EdgeS005G034082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G034082P03.a.lo = N3.frac (-1290873986779) (1099511627776) := by simp only [q11EdgeS005G034082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G034082P03.a.hi = N3.frac (-1290873986777) (1099511627776) := by simp only [q11EdgeS005G034082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G034082PE.getD 3 dflt).g.lo = q11EdgeS005G034082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G034082PE.getD 3 dflt).g.lo = N3.frac (297920100193) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G034082PE.getD 3 dflt).g.hi = q11EdgeS005G034082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G034082PE.getD 3 dflt).g.hi = N3.frac (148960050097) (274877906944) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G034082PE.getD 3 dflt).l.lo = q11EdgeS005G034082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G034082PE.getD 3 dflt).l.lo = N3.frac (-517569002843) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G034082PE.getD 3 dflt).l.hi = q11EdgeS005G034082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G034082PE.getD 3 dflt).l.hi = N3.frac (-64696125355) (274877906944) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G034082PE.getD 3 dflt).a.lo = q11EdgeS005G034082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G034082PE.getD 3 dflt).a.lo = N3.frac (-1290873986779) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G034082PE.getD 3 dflt).a.hi = q11EdgeS005G034082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G034082PE.getD 3 dflt).a.hi = N3.frac (-1290873986777) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-18823958542980600000 : Int) * (-64696125355 : Int) * (237134225751099595117115211776 : Int) = (19028705962093688327079890625 : Int) * 55212114413990544881 * 274877906944 := by decide +kernel
  have hBridge191 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) = N3.frac (19028705962093688327079890625) (237134225751099595117115211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-18823958542980600000 : Int) * (-517569002843 : Int) * (1897073806008796760936921694208 : Int) = (152229647697631879673341340625 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) = N3.frac (152229647697631879673341340625) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-12185574200803834777749 : Int) * (-1290873986777 : Int) * (12141272358456299269996298842931200 : Int) = (15730040749758601757662855359824973 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi) = N3.frac (15730040749758601757662855359824973) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (933944027573561482307407603302400 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-12185574200803834777749 : Int) * (-1290873986779 : Int) * (933944027573561482307407603302400 : Int) = (1210003134598690223543420233029267 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo) = N3.frac (1210003134598690223543420233029267) (933944027573561482307407603302400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((19028705962093688327079890625 : Int) * 12141272358456299269996298842931200 + (15730040749758601757662855359824973 : Int) * 237134225751099595117115211776) * (12141272358456299269996298842931200 : Int) = (16704310495017798600009345759824973 : Int) * 237134225751099595117115211776 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) = N3.frac (16704310495017798600009345759824973) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (933944027573561482307407603302400 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((152229647697631879673341340625 : Int) * 933944027573561482307407603302400 + (1210003134598690223543420233029267 : Int) * 1897073806008796760936921694208) * (12141272358456299269996298842931200 : Int) = (16704310495047816935973847609380471 : Int) * 1897073806008796760936921694208 * 933944027573561482307407603302400 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) = N3.frac (16704310495047816935973847609380471) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G034082P04.g.lo = N3.frac (618548339179) (1099511627776) := by simp only [q11EdgeS005G034082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G034082P04.g.hi = N3.frac (309274169591) (549755813888) := by simp only [q11EdgeS005G034082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G034082P04.l.lo = N3.frac (-214989406739) (2199023255552) := by simp only [q11EdgeS005G034082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G034082P04.l.hi = N3.frac (-13436837921) (137438953472) := by simp only [q11EdgeS005G034082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G034082P04.a.lo = N3.frac (-1349466316799) (1099511627776) := by simp only [q11EdgeS005G034082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G034082P04.a.hi = N3.frac (-1349466316797) (1099511627776) := by simp only [q11EdgeS005G034082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G034082PE.getD 4 dflt).g.lo = q11EdgeS005G034082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G034082PE.getD 4 dflt).g.lo = N3.frac (618548339179) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G034082PE.getD 4 dflt).g.hi = q11EdgeS005G034082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G034082PE.getD 4 dflt).g.hi = N3.frac (309274169591) (549755813888) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G034082PE.getD 4 dflt).l.lo = q11EdgeS005G034082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G034082PE.getD 4 dflt).l.lo = N3.frac (-214989406739) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G034082PE.getD 4 dflt).l.hi = q11EdgeS005G034082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G034082PE.getD 4 dflt).l.hi = N3.frac (-13436837921) (137438953472) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G034082PE.getD 4 dflt).a.lo = q11EdgeS005G034082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G034082PE.getD 4 dflt).a.lo = N3.frac (-1349466316799) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G034082PE.getD 4 dflt).a.hi = q11EdgeS005G034082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G034082PE.getD 4 dflt).a.hi = N3.frac (-1349466316797) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (9120547144273061350658277376 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-18823958542980600000 : Int) * (-13436837921 : Int) * (9120547144273061350658277376 : Int) = (304007788429872156787659375 : Int) * 55212114413990544881 * 137438953472 := by decide +kernel
  have hBridge239 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) = N3.frac (304007788429872156787659375) (9120547144273061350658277376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-18823958542980600000 : Int) * (-214989406739 : Int) * (1897073806008796760936921694208 : Int) = (63233619994295781668535365625 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) = N3.frac (63233619994295781668535365625) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-12185574200803834777749 : Int) * (-1349466316797 : Int) * (12141272358456299269996298842931200 : Int) = (16444021934815297794242278120549953 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi) = N3.frac (16444021934815297794242278120549953) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-12185574200803834777749 : Int) * (-1349466316799 : Int) * (12141272358456299269996298842931200 : Int) = (16444021934839668942643885790105451 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo) = N3.frac (16444021934839668942643885790105451) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (9120547144273061350658277376 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((304007788429872156787659375 : Int) * 12141272358456299269996298842931200 + (16444021934815297794242278120549953 : Int) * 9120547144273061350658277376) * (12141272358456299269996298842931200 : Int) = (16848717102773143609358010280549953 : Int) * 9120547144273061350658277376 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)) = N3.frac (16848717102773143609358010280549953) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((63233619994295781668535365625 : Int) * 12141272358456299269996298842931200 + (16444021934839668942643885790105451 : Int) * 1897073806008796760936921694208) * (12141272358456299269996298842931200 : Int) = (16848717102803161945322512130105451 : Int) * 1897073806008796760936921694208 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)) = N3.frac (16848717102803161945322512130105451) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G034082P05.g.lo = N3.frac (623387829447) (1099511627776) := by simp only [q11EdgeS005G034082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G034082P05.g.hi = N3.frac (311693914725) (549755813888) := by simp only [q11EdgeS005G034082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G034082P05.l.lo = N3.frac (1725336479) (68719476736) := by simp only [q11EdgeS005G034082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G034082P05.l.hi = N3.frac (27605383665) (1099511627776) := by simp only [q11EdgeS005G034082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G034082P05.a.lo = N3.frac (-1394614110173) (1099511627776) := by simp only [q11EdgeS005G034082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G034082P05.a.hi = N3.frac (-1394614110171) (1099511627776) := by simp only [q11EdgeS005G034082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G034082PE.getD 5 dflt).g.lo = q11EdgeS005G034082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G034082PE.getD 5 dflt).g.lo = N3.frac (623387829447) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G034082PE.getD 5 dflt).g.hi = q11EdgeS005G034082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G034082PE.getD 5 dflt).g.hi = N3.frac (311693914725) (549755813888) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G034082PE.getD 5 dflt).l.lo = q11EdgeS005G034082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G034082PE.getD 5 dflt).l.lo = N3.frac (1725336479) (68719476736) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G034082PE.getD 5 dflt).l.hi = q11EdgeS005G034082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G034082PE.getD 5 dflt).l.hi = N3.frac (27605383665) (1099511627776) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G034082PE.getD 5 dflt).a.lo = q11EdgeS005G034082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G034082PE.getD 5 dflt).a.lo = N3.frac (-1394614110173) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G034082PE.getD 5 dflt).a.hi = q11EdgeS005G034082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G034082PE.getD 5 dflt).a.hi = N3.frac (-1394614110171) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (948536903004398380468460847104 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-18823958542980600000 : Int) * (27605383665 : Int) * (948536903004398380468460847104 : Int) = (-8119415588641153994560921875 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge287 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) = N3.frac (-8119415588641153994560921875) (948536903004398380468460847104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (59283556437774898779278802944 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-18823958542980600000 : Int) * (1725336479 : Int) * (59283556437774898779278802944 : Int) = (-507463474271689352645428125 : Int) * 55212114413990544881 * 68719476736 := by decide +kernel
  have hBridge292 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) = N3.frac (-507463474271689352645428125) (59283556437774898779278802944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-12185574200803834777749 : Int) * (-1394614110171 : Int) * (12141272358456299269996298842931200 : Int) = (16994173720976734511494925185385079 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi) = N3.frac (16994173720976734511494925185385079) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-12185574200803834777749 : Int) * (-1394614110173 : Int) * (12141272358456299269996298842931200 : Int) = (16994173721001105659896532854940577 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo) = N3.frac (16994173721001105659896532854940577) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (948536903004398380468460847104 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-8119415588641153994560921875 : Int) * 12141272358456299269996298842931200 + (16994173720976734511494925185385079 : Int) * 948536903004398380468460847104) * (12141272358456299269996298842931200 : Int) = (16890245201442127740364545385385079 : Int) * 948536903004398380468460847104 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi)) = N3.frac (16890245201442127740364545385385079) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (59283556437774898779278802944 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-507463474271689352645428125 : Int) * 12141272358456299269996298842931200 + (16994173721001105659896532854940577 : Int) * 59283556437774898779278802944) * (12141272358456299269996298842931200 : Int) = (16890245201470263680474749174940577 : Int) * 59283556437774898779278802944 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo)) = N3.frac (16890245201470263680474749174940577) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G034082P06.g.lo = N3.frac (153052017911) (274877906944) := by simp only [q11EdgeS005G034082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G034082P06.g.hi = N3.frac (306104035829) (549755813888) := by simp only [q11EdgeS005G034082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G034082P06.l.lo = N3.frac (18652825321) (137438953472) := by simp only [q11EdgeS005G034082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G034082P06.l.hi = N3.frac (298445205159) (2199023255552) := by simp only [q11EdgeS005G034082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G034082P06.a.lo = N3.frac (-1430357075825) (1099511627776) := by simp only [q11EdgeS005G034082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G034082P06.a.hi = N3.frac (-1430357075823) (1099511627776) := by simp only [q11EdgeS005G034082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G034082PE.getD 6 dflt).g.lo = q11EdgeS005G034082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G034082PE.getD 6 dflt).g.lo = N3.frac (153052017911) (274877906944) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G034082PE.getD 6 dflt).g.hi = q11EdgeS005G034082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G034082PE.getD 6 dflt).g.hi = N3.frac (306104035829) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G034082PE.getD 6 dflt).l.lo = q11EdgeS005G034082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G034082PE.getD 6 dflt).l.lo = N3.frac (18652825321) (137438953472) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G034082PE.getD 6 dflt).l.hi = q11EdgeS005G034082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G034082PE.getD 6 dflt).l.hi = N3.frac (298445205159) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G034082PE.getD 6 dflt).a.lo = q11EdgeS005G034082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G034082PE.getD 6 dflt).a.lo = N3.frac (-1430357075825) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G034082PE.getD 6 dflt).a.hi = q11EdgeS005G034082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G034082PE.getD 6 dflt).a.hi = N3.frac (-1430357075823) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-18823958542980600000 : Int) * (298445205159 : Int) * (1897073806008796760936921694208 : Int) = (-87780002644755560724326803125 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) = N3.frac (-87780002644755560724326803125) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (9120547144273061350658277376 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-18823958542980600000 : Int) * (18652825321 : Int) * (9120547144273061350658277376 : Int) = (-422019243451878368379534375 : Int) * 55212114413990544881 * 137438953472 := by decide +kernel
  have hBridge340 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) = N3.frac (-422019243451878368379534375) (9120547144273061350658277376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (933944027573561482307407603302400 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-12185574200803834777749 : Int) * (-1430357075823 : Int) * (933944027573561482307407603302400 : Int) = (1340747867775843332980453134327879 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi) = N3.frac (1340747867775843332980453134327879) (933944027573561482307407603302400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (485650894338251970799851953717248 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-12185574200803834777749 : Int) * (-1430357075825 : Int) * (485650894338251970799851953717248 : Int) = (697188891244413379085899936632717 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo) = N3.frac (697188891244413379085899936632717) (485650894338251970799851953717248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (933944027573561482307407603302400 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-87780002644755560724326803125 : Int) * 933944027573561482307407603302400 + (1340747867775843332980453134327879 : Int) * 1897073806008796760936921694208) * (12141272358456299269996298842931200 : Int) = (16867930264159527740110199206262427 : Int) * 1897073806008796760936921694208 * 933944027573561482307407603302400 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi)) = N3.frac (16867930264159527740110199206262427) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (9120547144273061350658277376 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (485650894338251970799851953717248 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (485650894338251970799851953717248 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-422019243451878368379534375 : Int) * 485650894338251970799851953717248 + (697188891244413379085899936632717 : Int) * 9120547144273061350658277376) * (485650894338251970799851953717248 : Int) = (674717210569087759726426490232717 : Int) * 9120547144273061350658277376 * 485650894338251970799851953717248 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo)) = N3.frac (674717210569087759726426490232717) (485650894338251970799851953717248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G034082P07.g.lo = N3.frac (293275589507) (549755813888) := by simp only [q11EdgeS005G034082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G034082P07.g.hi = N3.frac (586551179017) (1099511627776) := by simp only [q11EdgeS005G034082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G034082P07.l.lo = N3.frac (64892280067) (274877906944) := by simp only [q11EdgeS005G034082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G034082P07.l.hi = N3.frac (519138240539) (2199023255552) := by simp only [q11EdgeS005G034082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G034082P07.a.lo = N3.frac (-729649960795) (549755813888) := by simp only [q11EdgeS005G034082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G034082P07.a.hi = N3.frac (-364824980397) (274877906944) := by simp only [q11EdgeS005G034082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G034082PE.getD 7 dflt).g.lo = q11EdgeS005G034082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G034082PE.getD 7 dflt).g.lo = N3.frac (293275589507) (549755813888) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G034082PE.getD 7 dflt).g.hi = q11EdgeS005G034082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G034082PE.getD 7 dflt).g.hi = N3.frac (586551179017) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G034082PE.getD 7 dflt).l.lo = q11EdgeS005G034082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G034082PE.getD 7 dflt).l.lo = N3.frac (64892280067) (274877906944) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G034082PE.getD 7 dflt).l.hi = q11EdgeS005G034082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G034082PE.getD 7 dflt).l.hi = N3.frac (519138240539) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G034082PE.getD 7 dflt).a.lo = q11EdgeS005G034082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G034082PE.getD 7 dflt).a.lo = N3.frac (-729649960795) (549755813888) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G034082PE.getD 7 dflt).a.hi = q11EdgeS005G034082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G034082PE.getD 7 dflt).a.hi = N3.frac (-364824980397) (274877906944) := hBridge377.trans hBridge366
  have hInt379 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-18823958542980600000 : Int) * (519138240539 : Int) * (1897073806008796760936921694208 : Int) = (-152691198718469167075164740625 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) = N3.frac (-152691198718469167075164740625) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-18823958542980600000 : Int) * (64892280067 : Int) * (237134225751099595117115211776 : Int) = (-19086399839698349252307815625 : Int) * 55212114413990544881 * 274877906944 := by decide +kernel
  have hBridge388 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) = N3.frac (-19086399839698349252307815625) (237134225751099595117115211776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-12185574200803834777749 : Int) * (-364824980397 : Int) * (3035318089614074817499074710732800 : Int) = (4445601868934447964434705776786353 : Int) * 11042422882798108976200 * 274877906944 := by decide +kernel
  have hBridge393 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi) = N3.frac (4445601868934447964434705776786353) (3035318089614074817499074710732800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (1214127235845629926999629884293120 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-12185574200803834777749 : Int) * (-729649960795 : Int) * (1214127235845629926999629884293120 : Int) = (1778240747576216300614043077670091 : Int) * 11042422882798108976200 * 549755813888 := by decide +kernel
  have hBridge398 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo) = N3.frac (1778240747576216300614043077670091) (1214127235845629926999629884293120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-152691198718469167075164740625 : Int) * 3035318089614074817499074710732800 + (4445601868934447964434705776786353 : Int) * 1897073806008796760936921694208) * (3035318089614074817499074710732800 : Int) = (4201295950984897297114442191786353 : Int) * 1897073806008796760936921694208 * 3035318089614074817499074710732800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi)) = N3.frac (4201295950984897297114442191786353) (3035318089614074817499074710732800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (237134225751099595117115211776 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (1214127235845629926999629884293120 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (1214127235845629926999629884293120 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-19086399839698349252307815625 : Int) * 1214127235845629926999629884293120 + (1778240747576216300614043077670091 : Int) * 237134225751099595117115211776) * (1214127235845629926999629884293120 : Int) = (1680518380396960752442227061670091 : Int) * 237134225751099595117115211776 * 1214127235845629926999629884293120 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo)) = N3.frac (1680518380396960752442227061670091) (1214127235845629926999629884293120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G034082P08.g.lo = N3.frac (547711025637) (1099511627776) := by simp only [q11EdgeS005G034082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G034082P08.g.hi = N3.frac (68463878205) (137438953472) := by simp only [q11EdgeS005G034082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G034082P08.l.lo = N3.frac (720836539349) (2199023255552) := by simp only [q11EdgeS005G034082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G034082P08.l.hi = N3.frac (720836539351) (2199023255552) := by simp only [q11EdgeS005G034082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G034082P08.a.lo = N3.frac (-1483183828099) (1099511627776) := by simp only [q11EdgeS005G034082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G034082P08.a.hi = N3.frac (-1483183828097) (1099511627776) := by simp only [q11EdgeS005G034082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G034082PE.getD 8 dflt).g.lo = q11EdgeS005G034082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G034082PE.getD 8 dflt).g.lo = N3.frac (547711025637) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G034082PE.getD 8 dflt).g.hi = q11EdgeS005G034082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G034082PE.getD 8 dflt).g.hi = N3.frac (68463878205) (137438953472) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G034082PE.getD 8 dflt).l.lo = q11EdgeS005G034082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G034082PE.getD 8 dflt).l.lo = N3.frac (720836539349) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G034082PE.getD 8 dflt).l.hi = q11EdgeS005G034082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G034082PE.getD 8 dflt).l.hi = N3.frac (720836539351) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G034082PE.getD 8 dflt).a.lo = q11EdgeS005G034082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G034082PE.getD 8 dflt).a.lo = N3.frac (-1483183828099) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G034082PE.getD 8 dflt).a.hi = q11EdgeS005G034082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G034082PE.getD 8 dflt).a.hi = N3.frac (-1483183828097) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-18823958542980600000 : Int) * (720836539351 : Int) * (1897073806008796760936921694208 : Int) = (-212015580203262935886399853125 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) = N3.frac (-212015580203262935886399853125) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-18823958542980600000 : Int) * (720836539349 : Int) * (1897073806008796760936921694208 : Int) = (-212015580202674687181931709375 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) = N3.frac (-212015580202674687181931709375) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-12185574200803834777749 : Int) * (-1483183828097 : Int) * (12141272358456299269996298842931200 : Int) = (18073446590708273040219263016613653 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi) = N3.frac (18073446590708273040219263016613653) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-12185574200803834777749 : Int) * (-1483183828099 : Int) * (12141272358456299269996298842931200 : Int) = (18073446590732644188620870686169151 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo) = N3.frac (18073446590732644188620870686169151) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-212015580203262935886399853125 : Int) * 12141272358456299269996298842931200 + (18073446590708273040219263016613653 : Int) * 1897073806008796760936921694208) * (12141272358456299269996298842931200 : Int) = (16716546877407390250546303956613653 : Int) * 1897073806008796760936921694208 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi)) = N3.frac (16716546877407390250546303956613653) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-212015580202674687181931709375 : Int) * 12141272358456299269996298842931200 + (18073446590732644188620870686169151 : Int) * 1897073806008796760936921694208) * (12141272358456299269996298842931200 : Int) = (16716546877435526190656507746169151 : Int) * 1897073806008796760936921694208 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo)) = N3.frac (16716546877435526190656507746169151) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G034082F00.g.lo = N3.frac (-53795307769) (137438953472) := by simp only [q11EdgeS005G034082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G034082F00.g.hi = N3.frac (-215181231075) (549755813888) := by simp only [q11EdgeS005G034082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G034082F00.l.lo = N3.frac (-1523543794123) (2199023255552) := by simp only [q11EdgeS005G034082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G034082F00.l.hi = N3.frac (-1523543794121) (2199023255552) := by simp only [q11EdgeS005G034082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G034082F00.a.lo = N3.frac (1004961730899) (1099511627776) := by simp only [q11EdgeS005G034082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G034082F00.a.hi = N3.frac (1004961730901) (1099511627776) := by simp only [q11EdgeS005G034082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G034082FE.getD 0 dflt).g.lo = q11EdgeS005G034082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G034082FE.getD 0 dflt).g.lo = N3.frac (-53795307769) (137438953472) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G034082FE.getD 0 dflt).g.hi = q11EdgeS005G034082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G034082FE.getD 0 dflt).g.hi = N3.frac (-215181231075) (549755813888) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G034082FE.getD 0 dflt).l.lo = q11EdgeS005G034082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G034082FE.getD 0 dflt).l.lo = N3.frac (-1523543794123) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G034082FE.getD 0 dflt).l.hi = q11EdgeS005G034082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G034082FE.getD 0 dflt).l.hi = N3.frac (-1523543794121) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G034082FE.getD 0 dflt).a.lo = q11EdgeS005G034082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G034082FE.getD 0 dflt).a.lo = N3.frac (1004961730899) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G034082FE.getD 0 dflt).a.hi = q11EdgeS005G034082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G034082FE.getD 0 dflt).a.hi = N3.frac (1004961730901) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-18823958542980600000 : Int) * (-1523543794121 : Int) * (1897073806008796760936921694208 : Int) = (448111331546079287126516446875 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) = N3.frac (448111331546079287126516446875) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (145928754308368981610532438016 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-18823958542980600000 : Int) * (-1523543794123 : Int) * (145928754308368981610532438016 : Int) = (34470102426666733525460353125 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) = N3.frac (34470102426666733525460353125) (145928754308368981610532438016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-12185574200803834777749 : Int) * (1004961730901 : Int) * (12141272358456299269996298842931200 : Int) = (-12246035740862391543805055680521849 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi) = N3.frac (-12246035740862391543805055680521849) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-12185574200803834777749 : Int) * (1004961730899 : Int) * (12141272358456299269996298842931200 : Int) = (-12246035740838020395403448010966351 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo) = N3.frac (-12246035740838020395403448010966351) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (933944027573561482307407603302400 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((448111331546079287126516446875 : Int) * 12141272358456299269996298842931200 + (-12246035740862391543805055680521849 : Int) * 1897073806008796760936921694208) * (933944027573561482307407603302400 : Int) = (-721394093766729546630411570809373 : Int) * 1897073806008796760936921694208 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi)) = N3.frac (-721394093766729546630411570809373) (933944027573561482307407603302400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (145928754308368981610532438016 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((34470102426666733525460353125 : Int) * 12141272358456299269996298842931200 + (-12246035740838020395403448010966351 : Int) * 145928754308368981610532438016) * (12141272358456299269996298842931200 : Int) = (-9378123218939348166085146630966351 : Int) * 145928754308368981610532438016 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo)) = N3.frac (-9378123218939348166085146630966351) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G034082F01.g.lo = N3.frac (-265907834443) (549755813888) := by simp only [q11EdgeS005G034082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G034082F01.g.hi = N3.frac (-531815668883) (1099511627776) := by simp only [q11EdgeS005G034082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G034082F01.l.lo = N3.frac (785173235815) (2199023255552) := by simp only [q11EdgeS005G034082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G034082F01.l.hi = N3.frac (785173235817) (2199023255552) := by simp only [q11EdgeS005G034082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G034082F01.a.lo = N3.frac (745164727627) (549755813888) := by simp only [q11EdgeS005G034082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G034082F01.a.hi = N3.frac (186291181907) (137438953472) := by simp only [q11EdgeS005G034082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G034082FE.getD 1 dflt).g.lo = q11EdgeS005G034082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G034082FE.getD 1 dflt).g.lo = N3.frac (-265907834443) (549755813888) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G034082FE.getD 1 dflt).g.hi = q11EdgeS005G034082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G034082FE.getD 1 dflt).g.hi = N3.frac (-531815668883) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G034082FE.getD 1 dflt).l.lo = q11EdgeS005G034082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G034082FE.getD 1 dflt).l.lo = N3.frac (785173235815) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G034082FE.getD 1 dflt).l.hi = q11EdgeS005G034082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G034082FE.getD 1 dflt).l.hi = N3.frac (785173235817) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G034082FE.getD 1 dflt).a.lo = q11EdgeS005G034082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G034082FE.getD 1 dflt).a.lo = N3.frac (745164727627) (549755813888) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G034082FE.getD 1 dflt).a.hi = q11EdgeS005G034082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G034082FE.getD 1 dflt).a.hi = N3.frac (186291181907) (137438953472) := hBridge521.trans hBridge510
  have hInt523 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-18823958542980600000 : Int) * (785173235817 : Int) * (1897073806008796760936921694208 : Int) = (-230938569376205287091502346875 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) = N3.frac (-230938569376205287091502346875) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-18823958542980600000 : Int) * (785173235815 : Int) * (1897073806008796760936921694208 : Int) = (-230938569375617038387034203125 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) = N3.frac (-230938569375617038387034203125) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-12185574200803834777749 : Int) * (186291181907 : Int) * (1517659044807037408749537355366400 : Int) = (-2270065020083193330204811874987343 : Int) * 11042422882798108976200 * 137438953472 := by decide +kernel
  have hBridge537 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi) = N3.frac (-2270065020083193330204811874987343) (1517659044807037408749537355366400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-12185574200803834777749 : Int) * (745164727627 : Int) * (6070636179228149634998149421465600 : Int) = (-9080260080320587746618443665171623 : Int) * 11042422882798108976200 * 549755813888 := by decide +kernel
  have hBridge542 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo) = N3.frac (-9080260080320587746618443665171623) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-230938569376205287091502346875 : Int) * 1517659044807037408749537355366400 + (-2270065020083193330204811874987343 : Int) * 1897073806008796760936921694208) * (1517659044807037408749537355366400 : Int) = (-2454815875584157559878013752487343 : Int) * 1897073806008796760936921694208 * 1517659044807037408749537355366400 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi)) = N3.frac (-2454815875584157559878013752487343) (1517659044807037408749537355366400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-230938569375617038387034203125 : Int) * 6070636179228149634998149421465600 + (-9080260080320587746618443665171623 : Int) * 1897073806008796760936921694208) * (6070636179228149634998149421465600 : Int) = (-9819263502322562269456953115171623 : Int) * 1897073806008796760936921694208 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo)) = N3.frac (-9819263502322562269456953115171623) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G034082F02.g.lo = N3.frac (173732800743) (1099511627776) := by simp only [q11EdgeS005G034082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G034082F02.g.hi = N3.frac (86866400465) (549755813888) := by simp only [q11EdgeS005G034082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G034082F02.l.lo = N3.frac (1939321140625) (2199023255552) := by simp only [q11EdgeS005G034082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G034082F02.l.hi = N3.frac (484830285195) (549755813888) := by simp only [q11EdgeS005G034082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G034082F02.a.lo = N3.frac (198465796379) (137438953472) := by simp only [q11EdgeS005G034082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G034082F02.a.hi = N3.frac (793863185517) (549755813888) := by simp only [q11EdgeS005G034082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G034082FE.getD 2 dflt).g.lo = q11EdgeS005G034082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G034082FE.getD 2 dflt).g.lo = N3.frac (173732800743) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G034082FE.getD 2 dflt).g.hi = q11EdgeS005G034082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G034082FE.getD 2 dflt).g.hi = N3.frac (86866400465) (549755813888) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G034082FE.getD 2 dflt).l.lo = q11EdgeS005G034082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G034082FE.getD 2 dflt).l.lo = N3.frac (1939321140625) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G034082FE.getD 2 dflt).l.hi = q11EdgeS005G034082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G034082FE.getD 2 dflt).l.hi = N3.frac (484830285195) (549755813888) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G034082FE.getD 2 dflt).a.lo = q11EdgeS005G034082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G034082FE.getD 2 dflt).a.lo = N3.frac (198465796379) (137438953472) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G034082FE.getD 2 dflt).a.hi = q11EdgeS005G034082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G034082FE.getD 2 dflt).a.hi = N3.frac (793863185517) (549755813888) := hBridge569.trans hBridge558
  have hInt571 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-18823958542980600000 : Int) * (484830285195 : Int) * (474268451502199190234230423552 : Int) = (-142600393576439702552378390625 : Int) * 55212114413990544881 * 549755813888 := by decide +kernel
  have hBridge575 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) = N3.frac (-142600393576439702552378390625) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-18823958542980600000 : Int) * (1939321140625 : Int) * (1897073806008796760936921694208 : Int) = (-570401574260169535613232421875 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) = N3.frac (-570401574260169535613232421875) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-12185574200803834777749 : Int) * (793863185517 : Int) * (6070636179228149634998149421465600 : Int) = (-9673678752403903698693170850661233 : Int) * 11042422882798108976200 * 549755813888 := by decide +kernel
  have hBridge585 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi) = N3.frac (-9673678752403903698693170850661233) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-12185574200803834777749 : Int) * (198465796379 : Int) * (1517659044807037408749537355366400 : Int) = (-2418419688097929531123091753970871 : Int) * 11042422882798108976200 * 137438953472 := by decide +kernel
  have hBridge590 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo) = N3.frac (-2418419688097929531123091753970871) (1517659044807037408749537355366400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-142600393576439702552378390625 : Int) * 6070636179228149634998149421465600 + (-9673678752403903698693170850661233 : Int) * 474268451502199190234230423552) * (6070636179228149634998149421465600 : Int) = (-11498963790182331891363614250661233 : Int) * 474268451502199190234230423552 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi)) = N3.frac (-11498963790182331891363614250661233) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-570401574260169535613232421875 : Int) * 1517659044807037408749537355366400 + (-2418419688097929531123091753970871 : Int) * 1897073806008796760936921694208) * (1517659044807037408749537355366400 : Int) = (-2874740947506065159613677691470871 : Int) * 1897073806008796760936921694208 * 1517659044807037408749537355366400 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo)) = N3.frac (-2874740947506065159613677691470871) (1517659044807037408749537355366400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G034082F03.g.lo = N3.frac (1343668572107) (1099511627776) := by simp only [q11EdgeS005G034082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G034082F03.g.hi = N3.frac (335917143103) (274877906944) := by simp only [q11EdgeS005G034082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G034082F03.l.lo = N3.frac (168590312577) (137438953472) := by simp only [q11EdgeS005G034082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G034082F03.l.hi = N3.frac (2697445001411) (2199023255552) := by simp only [q11EdgeS005G034082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G034082F03.a.lo = N3.frac (1628503246043) (1099511627776) := by simp only [q11EdgeS005G034082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G034082F03.a.hi = N3.frac (1628503246045) (1099511627776) := by simp only [q11EdgeS005G034082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G034082FE.getD 3 dflt).g.lo = q11EdgeS005G034082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G034082FE.getD 3 dflt).g.lo = N3.frac (1343668572107) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G034082FE.getD 3 dflt).g.hi = q11EdgeS005G034082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G034082FE.getD 3 dflt).g.hi = N3.frac (335917143103) (274877906944) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G034082FE.getD 3 dflt).l.lo = q11EdgeS005G034082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G034082FE.getD 3 dflt).l.lo = N3.frac (168590312577) (137438953472) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G034082FE.getD 3 dflt).l.hi = q11EdgeS005G034082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G034082FE.getD 3 dflt).l.hi = N3.frac (2697445001411) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G034082FE.getD 3 dflt).a.lo = q11EdgeS005G034082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G034082FE.getD 3 dflt).a.lo = N3.frac (1628503246043) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G034082FE.getD 3 dflt).a.hi = q11EdgeS005G034082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G034082FE.getD 3 dflt).a.hi = N3.frac (1628503246045) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-18823958542980600000 : Int) * (2697445001411 : Int) * (1897073806008796760936921694208 : Int) = (-793384263727045469861650415625 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) = N3.frac (-793384263727045469861650415625) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (118567112875549797558557605888 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-18823958542980600000 : Int) * (168590312577 : Int) * (118567112875549797558557605888 : Int) = (-49586516479649825675734471875 : Int) * 55212114413990544881 * 137438953472 := by decide +kernel
  have hBridge628 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) = N3.frac (-49586516479649825675734471875) (118567112875549797558557605888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (186788805514712296461481520660480 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-12185574200803834777749 : Int) * (1628503246045 : Int) * (186788805514712296461481520660480 : Int) = (-305296109860480793597663194434657 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi) = N3.frac (-305296109860480793597663194434657) (186788805514712296461481520660480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-12185574200803834777749 : Int) * (1628503246043 : Int) * (12141272358456299269996298842931200 : Int) = (-19844247140906880435446499968697207 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo) = N3.frac (-19844247140906880435446499968697207) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (186788805514712296461481520660480 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (2428254471691259853999259768586240 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-793384263727045469861650415625 : Int) * 186788805514712296461481520660480 + (-305296109860480793597663194434657 : Int) * 1897073806008796760936921694208) * (2428254471691259853999259768586240 : Int) = (-4984381285756868518192534059650541 : Int) * 1897073806008796760936921694208 * 186788805514712296461481520660480 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi)) = N3.frac (-4984381285756868518192534059650541) (2428254471691259853999259768586240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (118567112875549797558557605888 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-49586516479649825675734471875 : Int) * 12141272358456299269996298842931200 + (-19844247140906880435446499968697207 : Int) * 118567112875549797558557605888) * (12141272358456299269996298842931200 : Int) = (-24921906428423022584641709888697207 : Int) * 118567112875549797558557605888 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo)) = N3.frac (-24921906428423022584641709888697207) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G034082F04.g.lo = N3.frac (1419684814153) (549755813888) := by simp only [q11EdgeS005G034082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G034082F04.g.hi = N3.frac (354921203539) (137438953472) := by simp only [q11EdgeS005G034082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G034082F04.l.lo = N3.frac (3261428548667) (2199023255552) := by simp only [q11EdgeS005G034082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G034082F04.l.hi = N3.frac (3261428548669) (2199023255552) := by simp only [q11EdgeS005G034082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G034082F04.a.lo = N3.frac (1650851091149) (1099511627776) := by simp only [q11EdgeS005G034082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G034082F04.a.hi = N3.frac (1650851091151) (1099511627776) := by simp only [q11EdgeS005G034082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G034082FE.getD 4 dflt).g.lo = q11EdgeS005G034082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G034082FE.getD 4 dflt).g.lo = N3.frac (1419684814153) (549755813888) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G034082FE.getD 4 dflt).g.hi = q11EdgeS005G034082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G034082FE.getD 4 dflt).g.hi = N3.frac (354921203539) (137438953472) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G034082FE.getD 4 dflt).l.lo = q11EdgeS005G034082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G034082FE.getD 4 dflt).l.lo = N3.frac (3261428548667) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G034082FE.getD 4 dflt).l.hi = q11EdgeS005G034082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G034082FE.getD 4 dflt).l.hi = N3.frac (3261428548669) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G034082FE.getD 4 dflt).a.lo = q11EdgeS005G034082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G034082FE.getD 4 dflt).a.lo = N3.frac (1650851091149) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G034082FE.getD 4 dflt).a.hi = q11EdgeS005G034082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G034082FE.getD 4 dflt).a.hi = N3.frac (1650851091151) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-18823958542980600000 : Int) * (3261428548669 : Int) * (1897073806008796760936921694208 : Int) = (-959265559234978783053481584375 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.hi) = N3.frac (-959265559234978783053481584375) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-18823958542980600000 : Int) * (3261428548667 : Int) * (1897073806008796760936921694208 : Int) = (-959265559234390534349013440625 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.lo) = N3.frac (-959265559234390534349013440625) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-12185574200803834777749 : Int) * (1650851091151 : Int) * (12141272358456299269996298842931200 : Int) = (-20116568465698485424152058225599099 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.hi) = N3.frac (-20116568465698485424152058225599099) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (933944027573561482307407603302400 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-12185574200803834777749 : Int) * (1650851091149 : Int) * (933944027573561482307407603302400 : Int) = (-1547428343513393405826957735080277 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.lo) = N3.frac (-1547428343513393405826957735080277) (933944027573561482307407603302400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-959265559234978783053481584375 : Int) * 12141272358456299269996298842931200 + (-20116568465698485424152058225599099 : Int) * 1897073806008796760936921694208) * (12141272358456299269996298842931200 : Int) = (-26255868044802349635694340365599099 : Int) * 1897073806008796760936921694208 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.hi)) = N3.frac (-26255868044802349635694340365599099) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (933944027573561482307407603302400 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-959265559234390534349013440625 : Int) * 933944027573561482307407603302400 + (-1547428343513393405826957735080277 : Int) * 1897073806008796760936921694208) * (12141272358456299269996298842931200 : Int) = (-26255868044774213695584136576043601 : Int) * 1897073806008796760936921694208 * 933944027573561482307407603302400 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.lo)) = N3.frac (-26255868044774213695584136576043601) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G034082E0.g.lo = N3.frac (33342626159) (274877906944) := by simp only [q11EdgeS005G034082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G034082E0.g.hi = N3.frac (66685252319) (549755813888) := by simp only [q11EdgeS005G034082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G034082E0.l.lo = N3.frac (-2488015887517) (2199023255552) := by simp only [q11EdgeS005G034082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G034082E0.l.hi = N3.frac (-1244007943757) (1099511627776) := by simp only [q11EdgeS005G034082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G034082E0.a.lo = N3.frac (-360557764369) (1099511627776) := by simp only [q11EdgeS005G034082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G034082E0.a.hi = N3.frac (-360557764367) (1099511627776) := by simp only [q11EdgeS005G034082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (948536903004398380468460847104 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-18823958542980600000 : Int) * (-1244007943757 : Int) * (948536903004398380468460847104 : Int) = (365893030631567342374095534375 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge707 : (q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) = N3.frac (365893030631567342374095534375) (948536903004398380468460847104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-18823958542980600000 : Int) * (-2488015887517 : Int) * (1897073806008796760936921694208 : Int) = (731786061264017057804893284375 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) = N3.frac (731786061264017057804893284375) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-12185574200803834777749 : Int) * (-360557764367 : Int) * (12141272358456299269996298842931200 : Int) = (4393603391370023401785623756669883 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi) = N3.frac (4393603391370023401785623756669883) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-12185574200803834777749 : Int) * (-360557764369 : Int) * (12141272358456299269996298842931200 : Int) = (4393603391394394550187231426225381 : Int) * 11042422882798108976200 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo) = N3.frac (4393603391394394550187231426225381) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (948536903004398380468460847104 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((365893030631567342374095534375 : Int) * 12141272358456299269996298842931200 + (4393603391370023401785623756669883 : Int) * 948536903004398380468460847104) * (12141272358456299269996298842931200 : Int) = (9077034183454085384174046596669883 : Int) * 948536903004398380468460847104 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)) = N3.frac (9077034183454085384174046596669883) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((731786061264017057804893284375 : Int) * 12141272358456299269996298842931200 + (4393603391394394550187231426225381 : Int) * 1897073806008796760936921694208) * (12141272358456299269996298842931200 : Int) = (9077034183484103720138548446225381 : Int) * 1897073806008796760936921694208 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)) = N3.frac (9077034183484103720138548446225381) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G034082E2.g.lo = N3.frac (89528195255) (1099511627776) := by simp only [q11EdgeS005G034082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G034082E2.g.hi = N3.frac (44764097629) (549755813888) := by simp only [q11EdgeS005G034082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G034082E2.l.lo = N3.frac (1658537592319) (2199023255552) := by simp only [q11EdgeS005G034082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G034082E2.l.hi = N3.frac (1658537592321) (2199023255552) := by simp only [q11EdgeS005G034082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G034082E2.a.lo = N3.frac (-196077326617) (137438953472) := by simp only [q11EdgeS005G034082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G034082E2.a.hi = N3.frac (-784309306467) (549755813888) := by simp only [q11EdgeS005G034082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-18823958542980600000 : Int) * (1658537592321 : Int) * (1897073806008796760936921694208 : Int) = (-487816294997271304984562071875 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.hi) = N3.frac (-487816294997271304984562071875) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-18823958542980600000 : Int) * (1658537592319 : Int) * (1897073806008796760936921694208 : Int) = (-487816294996683056280093928125 : Int) * 55212114413990544881 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.lo) = N3.frac (-487816294996683056280093928125) (1897073806008796760936921694208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-12185574200803834777749 : Int) * (-784309306467 : Int) * (6070636179228149634998149421465600 : Int) = (9557259250334623448450373273402783 : Int) * 11042422882798108976200 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.hi) = N3.frac (9557259250334623448450373273402783) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-12185574200803834777749 : Int) * (-196077326617 : Int) * (1517659044807037408749537355366400 : Int) = (2389314812586702255662794277045133 : Int) * 11042422882798108976200 * 137438953472 := by decide +kernel
  have hBridge758 : (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.lo) = N3.frac (2389314812586702255662794277045133) (1517659044807037408749537355366400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-487816294997271304984562071875 : Int) * 6070636179228149634998149421465600 + (9557259250334623448450373273402783 : Int) * 1897073806008796760936921694208) * (6070636179228149634998149421465600 : Int) = (7996247106343355272499774643402783 : Int) * 1897073806008796760936921694208 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.hi)) = N3.frac (7996247106343355272499774643402783) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (1897073806008796760936921694208 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-487816294996683056280093928125 : Int) * 1517659044807037408749537355366400 + (2389314812586702255662794277045133 : Int) * 1897073806008796760936921694208) * (1517659044807037408749537355366400 : Int) = (1999061776589355810638719134545133 : Int) * 1897073806008796760936921694208 * 1517659044807037408749537355366400 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.lo)) = N3.frac (1999061776589355810638719134545133) (1517659044807037408749537355366400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (933944027573561482307407603302400 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((3663725610639717470989685048012901 : Int) * 12141272358456299269996298842931200 - (15781589803147147076871375201167307 : Int) * 3035318089614074817499074710732800) * (933944027573561482307407603302400 : Int) = (-86668258506790553300971923778131 : Int) * 3035318089614074817499074710732800 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))) = N3.frac (-86668258506790553300971923778131) (933944027573561482307407603302400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (466972013786780741153703801651200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((563650093945654070156497845446427 : Int) * 12141272358456299269996298842931200 - (15781589803100187178218190811611809 : Int) * 466972013786780741153703801651200) * (12141272358456299269996298842931200 : Int) = (-1126687360513181354149246830004707 : Int) * 466972013786780741153703801651200 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))) = N3.frac (-1126687360513181354149246830004707) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (933944027573561482307407603302400 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (29185750861673796322106487603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-86668258506790553300971923778131 : Int) * (29185750861673796322106487603200000000000000 : Int) = (-202225936515844624368934488815639 : Int) * 93750000000 * 933944027573561482307407603302400 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)))) = N3.frac (-202225936515844624368934488815639) (29185750861673796322106487603200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-1126687360513181354149246830004707 : Int) * (379414761201759352187384338841600000000000000 : Int) = (-2628937174530756493014909270010983 : Int) * 93750000000 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)))) = N3.frac (-2628937174530756493014909270010983) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (29185750861673796322106487603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (29185750861673796322106487603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 29185750861673796322106487603200000000000000 + (-202225936515844624368934488815639 : Int) * 1) * (29185750861673796322106487603200000000000000 : Int) = (-202225936515844624368934488815639 : Int) * 1 * 29185750861673796322106487603200000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) = N3.frac (-202225936515844624368934488815639) (29185750861673796322106487603200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 379414761201759352187384338841600000000000000 + (-2628937174530756493014909270010983 : Int) * 1) * (379414761201759352187384338841600000000000000 : Int) = (-2628937174530756493014909270010983 : Int) * 1 * 379414761201759352187384338841600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) = N3.frac (-2628937174530756493014909270010983) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (2428254471691259853999259768586240 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((15781589803100187178218190811611809 : Int) * 2428254471691259853999259768586240 - (3277864921237562129613516054928923 : Int) * 12141272358456299269996298842931200) * (6070636179228149634998149421465600 : Int) = (-303867401543811734924694731516403 : Int) * 12141272358456299269996298842931200 * 2428254471691259853999259768586240 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))) = N3.frac (-303867401543811734924694731516403) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (1214127235845629926999629884293120 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((15781589803147147076871375201167307 : Int) * 12141272358456299269996298842931200 - (16389324606159674707957376485089117 : Int) * 12141272358456299269996298842931200) * (1214127235845629926999629884293120 : Int) = (-60773480301252763108600128392181 : Int) * 12141272358456299269996298842931200 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))) = N3.frac (-60773480301252763108600128392181) (1214127235845629926999629884293120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-303867401543811734924694731516403 : Int) * (1 : Int) = (0 : Int) * 1 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (1214127235845629926999629884293120 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-60773480301252763108600128392181 : Int) * (1 : Int) = (0 : Int) * 1 * 1214127235845629926999629884293120 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (29185750861673796322106487603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (29185750861673796322106487603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-202225936515844624368934488815639 : Int) * 1 + (0 : Int) * 29185750861673796322106487603200000000000000) * (29185750861673796322106487603200000000000000 : Int) = (-202225936515844624368934488815639 : Int) * 29185750861673796322106487603200000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))))) = N3.frac (-202225936515844624368934488815639) (29185750861673796322106487603200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-2628937174530756493014909270010983 : Int) * 1 + (0 : Int) * 379414761201759352187384338841600000000000000) * (379414761201759352187384338841600000000000000 : Int) = (-2628937174530756493014909270010983 : Int) * 379414761201759352187384338841600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))))) = N3.frac (-2628937174530756493014909270010983) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((16389324606159674707957376485089117 : Int) * 12141272358456299269996298842931200 - (16704310495047816935973847609380471 : Int) * 12141272358456299269996298842931200) * (6070636179228149634998149421465600 : Int) = (-157492944444071114008235562145677 : Int) * 12141272358456299269996298842931200 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo))) = N3.frac (-157492944444071114008235562145677) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (2428254471691259853999259768586240 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((3277864921237562129613516054928923 : Int) * 12141272358456299269996298842931200 - (16704310495017798600009345759824973 : Int) * 2428254471691259853999259768586240) * (6070636179228149634998149421465600 : Int) = (-157492944414993975970882742590179 : Int) * 2428254471691259853999259768586240 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi))) = N3.frac (-157492944414993975970882742590179) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (30353180896140748174990747107328000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-157492944444071114008235562145677 : Int) * (30353180896140748174990747107328000000000000 : Int) = (-226165446254294791678518506258920393539427 : Int) * 15000000000 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)))) = N3.frac (-226165446254294791678518506258920393539427) (30353180896140748174990747107328000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (30353180896140748174990747107328000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-157492944414993975970882742590179 : Int) * (30353180896140748174990747107328000000000000 : Int) = (-226165446212538991612497229760846522096429 : Int) * 15000000000 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)))) = N3.frac (-226165446212538991612497229760846522096429) (30353180896140748174990747107328000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (29185750861673796322106487603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (30353180896140748174990747107328000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-202225936515844624368934488815639 : Int) * 30353180896140748174990747107328000000000000 + (-226165446254294791678518506258920393539427 : Int) * 29185750861673796322106487603200000000000000) * (758829522403518704374768677683200000000000000 : Int) = (-5654136161615244141374922890065306547692289 : Int) * 29185750861673796322106487603200000000000000 * 30353180896140748174990747107328000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo))))) = N3.frac (-5654136161615244141374922890065306547692289) (758829522403518704374768677683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (30353180896140748174990747107328000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-2628937174530756493014909270010983 : Int) * 30353180896140748174990747107328000000000000 + (-226165446212538991612497229760846522096429 : Int) * 379414761201759352187384338841600000000000000) * (758829522403518704374768677683200000000000000 : Int) = (-5654136160571349139373943730050981592432691 : Int) * 379414761201759352187384338841600000000000000 * 30353180896140748174990747107328000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi))))) = N3.frac (-5654136160571349139373943730050981592432691) (758829522403518704374768677683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((16704310495017798600009345759824973 : Int) * 12141272358456299269996298842931200 - (16848717102803161945322512130105451 : Int) * 12141272358456299269996298842931200) * (6070636179228149634998149421465600 : Int) = (-72203303892681672656583185140239 : Int) * 12141272358456299269996298842931200 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo))) = N3.frac (-72203303892681672656583185140239) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((16704310495047816935973847609380471 : Int) * 12141272358456299269996298842931200 - (16848717102773143609358010280549953 : Int) * 12141272358456299269996298842931200) * (6070636179228149634998149421465600 : Int) = (-72203303862663336692081335584741 : Int) * 12141272358456299269996298842931200 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi))) = N3.frac (-72203303862663336692081335584741) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-72203303892681672656583185140239 : Int) * (758829522403518704374768677683200000000000000 : Int) = (-4980563072561974012151136189071744050737477 : Int) * 375000000000 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)))) = N3.frac (-4980563072561974012151136189071744050737477) (758829522403518704374768677683200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-72203303862663336692081335584741 : Int) * (758829522403518704374768677683200000000000000 : Int) = (-4980563070491317857319547117860237559540663 : Int) * 375000000000 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)))) = N3.frac (-4980563070491317857319547117860237559540663) (758829522403518704374768677683200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (29185750861673796322106487603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-5654136161615244141374922890065306547692289 : Int) * 758829522403518704374768677683200000000000000 + (-4980563072561974012151136189071744050737477 : Int) * 758829522403518704374768677683200000000000000) * (29185750861673796322106487603200000000000000 : Int) = (-409026893622200698212540733812963484554991 : Int) * 758829522403518704374768677683200000000000000 * 758829522403518704374768677683200000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo))))) = N3.frac (-409026893622200698212540733812963484554991) (29185750861673796322106487603200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-5654136160571349139373943730050981592432691 : Int) * 758829522403518704374768677683200000000000000 + (-4980563070491317857319547117860237559540663 : Int) * 758829522403518704374768677683200000000000000) * (379414761201759352187384338841600000000000000 : Int) = (-5317349615531333498346745423955609575986677 : Int) * 758829522403518704374768677683200000000000000 * 758829522403518704374768677683200000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi))))) = N3.frac (-5317349615531333498346745423955609575986677) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (379414761201759352187384338841600 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((16848717102773143609358010280549953 : Int) * 12141272358456299269996298842931200 - (16890245201470263680474749174940577 : Int) * 12141272358456299269996298842931200) * (379414761201759352187384338841600 : Int) = (-1297753084285002222398090449707 : Int) * 12141272358456299269996298842931200 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo))) = N3.frac (-1297753084285002222398090449707) (379414761201759352187384338841600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((16848717102803161945322512130105451 : Int) * 12141272358456299269996298842931200 - (16890245201442127740364545385385079 : Int) * 12141272358456299269996298842931200) * (3035318089614074817499074710732800 : Int) = (-10382024659741448760508313819907 : Int) * 12141272358456299269996298842931200 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi))) = N3.frac (-10382024659741448760508313819907) (3035318089614074817499074710732800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (379414761201759352187384338841600 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (948536903004398380468460847104000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-1297753084285002222398090449707 : Int) * (948536903004398380468460847104000000000000 : Int) = (-2256828880146727931994052354943483695253 : Int) * 7500000000 * 379414761201759352187384338841600 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo)))) = N3.frac (-2256828880146727931994052354943483695253) (948536903004398380468460847104000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (7588295224035187043747686776832000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-10382024659741448760508313819907 : Int) * (7588295224035187043747686776832000000000000 : Int) = (-18054631015890845642470535977986846181053 : Int) * 7500000000 * 3035318089614074817499074710732800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi)))) = N3.frac (-18054631015890845642470535977986846181053) (7588295224035187043747686776832000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (29185750861673796322106487603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (948536903004398380468460847104000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-409026893622200698212540733812963484554991 : Int) * 948536903004398380468460847104000000000000 + (-2256828880146727931994052354943483695253 : Int) * 29185750861673796322106487603200000000000000) * (379414761201759352187384338841600000000000000 : Int) = (-6220081169147300249560650481545918777316083 : Int) * 29185750861673796322106487603200000000000000 * 948536903004398380468460847104000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo))))) = N3.frac (-6220081169147300249560650481545918777316083) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (7588295224035187043747686776832000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-5317349615531333498346745423955609575986677 : Int) * 7588295224035187043747686776832000000000000 + (-18054631015890845642470535977986846181053 : Int) * 379414761201759352187384338841600000000000000) * (379414761201759352187384338841600000000000000 : Int) = (-6220081166325875780470272222854951885039327 : Int) * 379414761201759352187384338841600000000000000 * 7588295224035187043747686776832000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi))))) = N3.frac (-6220081166325875780470272222854951885039327) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (485650894338251970799851953717248 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((16890245201442127740364545385385079 : Int) * 485650894338251970799851953717248 - (674717210569087759726426490232717 : Int) * 12141272358456299269996298842931200) * (6070636179228149634998149421465600 : Int) = (11157468607466873601941564783577 : Int) * 12141272358456299269996298842931200 * 485650894338251970799851953717248 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo))) = N3.frac (11157468607466873601941564783577) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (242825447169125985399925976858624 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((16890245201470263680474749174940577 : Int) * 12141272358456299269996298842931200 - (16867930264159527740110199206262427 : Int) * 12141272358456299269996298842931200) * (242825447169125985399925976858624 : Int) = (446298746214718807290999373563 : Int) * 12141272358456299269996298842931200 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi))) = N3.frac (446298746214718807290999373563) (242825447169125985399925976858624) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (189707380600879676093692169420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (11157468607466873601941564783577 : Int) * (189707380600879676093692169420800000000000000 : Int) = (299074835970316946223277944724815021852129 : Int) * 93750000000 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo)))) = N3.frac (299074835970316946223277944724815021852129) (189707380600879676093692169420800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (242825447169125985399925976858624 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (7588295224035187043747686776832000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (446298746214718807290999373563 : Int) * (7588295224035187043747686776832000000000000 : Int) = (11962993490172042975799340429258872341651 : Int) * 93750000000 * 242825447169125985399925976858624 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi)))) = N3.frac (11962993490172042975799340429258872341651) (7588295224035187043747686776832000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (189707380600879676093692169420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (15176590448070374087495373553664000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-6220081169147300249560650481545918777316083 : Int) * 189707380600879676093692169420800000000000000 + (299074835970316946223277944724815021852129 : Int) * 379414761201759352187384338841600000000000000) * (15176590448070374087495373553664000000000000 : Int) = (-224877259888266654284563783683851549344473 : Int) * 379414761201759352187384338841600000000000000 * 189707380600879676093692169420800000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo))))) = N3.frac (-224877259888266654284563783683851549344473) (15176590448070374087495373553664000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (7588295224035187043747686776832000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-6220081166325875780470272222854951885039327 : Int) * 7588295224035187043747686776832000000000000 + (11962993490172042975799340429258872341651 : Int) * 379414761201759352187384338841600000000000000) * (379414761201759352187384338841600000000000000 : Int) = (-5621931491817273631680305201392008267956777 : Int) * 379414761201759352187384338841600000000000000 * 7588295224035187043747686776832000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi))))) = N3.frac (-5621931491817273631680305201392008267956777) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (1214127235845629926999629884293120 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((16867930264159527740110199206262427 : Int) * 1214127235845629926999629884293120 - (1680518380396960752442227061670091 : Int) * 12141272358456299269996298842931200) * (12141272358456299269996298842931200 : Int) = (62746460189920215687928589561517 : Int) * 12141272358456299269996298842931200 * 1214127235845629926999629884293120 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo))) = N3.frac (62746460189920215687928589561517) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (485650894338251970799851953717248 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((674717210569087759726426490232717 : Int) * 3035318089614074817499074710732800 - (4201295950984897297114442191786353 : Int) * 485650894338251970799851953717248) * (12141272358456299269996298842931200 : Int) = (62746460287604804702893488672513 : Int) * 485650894338251970799851953717248 * 3035318089614074817499074710732800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi))) = N3.frac (62746460287604804702893488672513) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (62746460189920215687928589561517 : Int) * (379414761201759352187384338841600000000000000 : Int) = (1960826880914091253517795018568096720146161 : Int) * 93750000000 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo)))) = N3.frac (1960826880914091253517795018568096720146161) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (62746460287604804702893488672513 : Int) * (379414761201759352187384338841600000000000000 : Int) = (1960826883966734660202886586115066753775829 : Int) * 93750000000 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi)))) = N3.frac (1960826883966734660202886586115066753775829) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (15176590448070374087495373553664000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (5928355643777489877927880294400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-224877259888266654284563783683851549344473 : Int) * 379414761201759352187384338841600000000000000 + (1960826880914091253517795018568096720146161 : Int) * 15176590448070374087495373553664000000000000) * (5928355643777489877927880294400000000000000 : Int) = (-57204759629571485993692180836378000210401 : Int) * 15176590448070374087495373553664000000000000 * 379414761201759352187384338841600000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo))))) = N3.frac (-57204759629571485993692180836378000210401) (5928355643777489877927880294400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (7296437715418449080526621900800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-5621931491817273631680305201392008267956777 : Int) * 379414761201759352187384338841600000000000000 + (1960826883966734660202886586115066753775829 : Int) * 379414761201759352187384338841600000000000000) * (7296437715418449080526621900800000000000000 : Int) = (-70405857843279595605334973370710413734249 : Int) * 379414761201759352187384338841600000000000000 * 379414761201759352187384338841600000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi))))) = N3.frac (-70405857843279595605334973370710413734249) (7296437715418449080526621900800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((4201295950984897297114442191786353 : Int) * 12141272358456299269996298842931200 - (16716546877435526190656507746169151 : Int) * 3035318089614074817499074710732800) * (12141272358456299269996298842931200 : Int) = (88636926504062997801261020976261 : Int) * 3035318089614074817499074710732800 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))) = N3.frac (88636926504062997801261020976261) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (1214127235845629926999629884293120 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((1680518380396960752442227061670091 : Int) * 12141272358456299269996298842931200 - (16716546877407390250546303956613653 : Int) * 1214127235845629926999629884293120) * (12141272358456299269996298842931200 : Int) = (88636926562217273875966660087257 : Int) * 1214127235845629926999629884293120 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))) = N3.frac (88636926562217273875966660087257) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (88636926504062997801261020976261 : Int) * (379414761201759352187384338841600000000000000 : Int) = (2769903953222423039121385906241069243007913 : Int) * 93750000000 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo)))) = N3.frac (2769903953222423039121385906241069243007913) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (88636926562217273875966660087257 : Int) * (379414761201759352187384338841600000000000000 : Int) = (2769903955039744166436552369768125696637581 : Int) * 93750000000 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi)))) = N3.frac (2769903955039744166436552369768125696637581) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (5928355643777489877927880294400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-57204759629571485993692180836378000210401 : Int) * 379414761201759352187384338841600000000000000 + (2769903953222423039121385906241069243007913 : Int) * 5928355643777489877927880294400000000000000) * (379414761201759352187384338841600000000000000 : Int) = (-891200663070152064474913667287122770457751 : Int) * 5928355643777489877927880294400000000000000 * 379414761201759352187384338841600000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))))) = N3.frac (-891200663070152064474913667287122770457751) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (7296437715418449080526621900800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-70405857843279595605334973370710413734249 : Int) * 379414761201759352187384338841600000000000000 + (2769903955039744166436552369768125696637581 : Int) * 7296437715418449080526621900800000000000000) * (379414761201759352187384338841600000000000000 : Int) = (-891200652810794805040866245508815817543367 : Int) * 7296437715418449080526621900800000000000000 * 379414761201759352187384338841600000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))))) = N3.frac (-891200652810794805040866245508815817543367) (379414761201759352187384338841600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-2454815875584157559878013752487343 : Int) * 12141272358456299269996298842931200 - (-9378123218939348166085146630966351 : Int) * 1517659044807037408749537355366400) * (12141272358456299269996298842931200 : Int) = (-10260403785733912312938963388932393 : Int) * 1517659044807037408749537355366400 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo))) = N3.frac (-10260403785733912312938963388932393) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (933944027573561482307407603302400 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-9819263502322562269456953115171623 : Int) * 933944027573561482307407603302400 - (-721394093766729546630411570809373 : Int) * 6070636179228149634998149421465600) * (12141272358456299269996298842931200 : Int) = (-10260403785677640432718555809821397 : Int) * 6070636179228149634998149421465600 * 933944027573561482307407603302400 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi))) = N3.frac (-10260403785677640432718555809821397) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-10260403785733912312938963388932393 : Int) * (758829522403518704374768677683200000000000000 : Int) = (-499028900181719602977286553368443673805847621 : Int) * 187500000000 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo)))) = N3.frac (-499028900181719602977286553368443673805847621) (758829522403518704374768677683200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-10260403785677640432718555809821397 : Int) * (758829522403518704374768677683200000000000000 : Int) = (-499028900178982742412735307511140411812435009 : Int) * 187500000000 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi)))) = N3.frac (-499028900178982742412735307511140411812435009) (758829522403518704374768677683200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 758829522403518704374768677683200000000000000 + (-499028900181719602977286553368443673805847621 : Int) * 1) * (758829522403518704374768677683200000000000000 : Int) = (-499028900181719602977286553368443673805847621 : Int) * 1 * 758829522403518704374768677683200000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo))))) = N3.frac (-499028900181719602977286553368443673805847621) (758829522403518704374768677683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 758829522403518704374768677683200000000000000 + (-499028900178982742412735307511140411812435009 : Int) * 1) * (758829522403518704374768677683200000000000000 : Int) = (-499028900178982742412735307511140411812435009 : Int) * 1 * 758829522403518704374768677683200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi))))) = N3.frac (-499028900178982742412735307511140411812435009) (758829522403518704374768677683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (607063617922814963499814942146560 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-11498963790182331891363614250661233 : Int) * 6070636179228149634998149421465600 - (-9819263502322562269456953115171623 : Int) * 6070636179228149634998149421465600) * (607063617922814963499814942146560 : Int) = (-167970028785976962190666113548961 : Int) * 6070636179228149634998149421465600 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo))) = N3.frac (-167970028785976962190666113548961) (607063617922814963499814942146560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (189707380600879676093692169420800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-2874740947506065159613677691470871 : Int) * 1517659044807037408749537355366400 - (-2454815875584157559878013752487343 : Int) * 1517659044807037408749537355366400) * (189707380600879676093692169420800 : Int) = (-52490633990238449966957992372941 : Int) * 1517659044807037408749537355366400 * 1517659044807037408749537355366400 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi))) = N3.frac (-52490633990238449966957992372941) (189707380600879676093692169420800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (607063617922814963499814942146560 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (60706361792281496349981494214656000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-167970028785976962190666113548961 : Int) * (60706361792281496349981494214656000000000000 : Int) = (-3650989131550914646748533202161519616044447 : Int) * 300000000000 * 607063617922814963499814942146560 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo)))) = N3.frac (-3650989131550914646748533202161519616044447) (60706361792281496349981494214656000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (189707380600879676093692169420800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (18970738060087967609369216942080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-52490633990238449966957992372941 : Int) * (18970738060087967609369216942080000000000000 : Int) = (-1140934103492735497353363530681448231841907 : Int) * 300000000000 * 189707380600879676093692169420800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi)))) = N3.frac (-1140934103492735497353363530681448231841907) (18970738060087967609369216942080000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (60706361792281496349981494214656000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (1517659044807037408749537355366400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-499028900181719602977286553368443673805847621 : Int) * 60706361792281496349981494214656000000000000 + (-3650989131550914646748533202161519616044447 : Int) * 758829522403518704374768677683200000000000000) * (1517659044807037408749537355366400000000000000 : Int) = (-1089332528652212072123286436790925338012806417 : Int) * 758829522403518704374768677683200000000000000 * 60706361792281496349981494214656000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo))))) = N3.frac (-1089332528652212072123286436790925338012806417) (1517659044807037408749537355366400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (18970738060087967609369216942080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-499028900178982742412735307511140411812435009 : Int) * 18970738060087967609369216942080000000000000 + (-1140934103492735497353363530681448231841907 : Int) * 758829522403518704374768677683200000000000000) * (758829522403518704374768677683200000000000000 : Int) = (-544666264318692162306869848738398341086111289 : Int) * 758829522403518704374768677683200000000000000 * 18970738060087967609369216942080000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi))))) = N3.frac (-544666264318692162306869848738398341086111289) (758829522403518704374768677683200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (2428254471691259853999259768586240 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-4984381285756868518192534059650541 : Int) * 1517659044807037408749537355366400 - (-2874740947506065159613677691470871 : Int) * 2428254471691259853999259768586240) * (12141272358456299269996298842931200 : Int) = (-1923978848735821314053248766485737 : Int) * 2428254471691259853999259768586240 * 1517659044807037408749537355366400 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo))) = N3.frac (-1923978848735821314053248766485737) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-24921906428423022584641709888697207 : Int) * 6070636179228149634998149421465600 - (-11498963790182331891363614250661233 : Int) * 12141272358456299269996298842931200) * (12141272358456299269996298842931200 : Int) = (-1923978848058358801914481387374741 : Int) * 12141272358456299269996298842931200 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi))) = N3.frac (-1923978848058358801914481387374741) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (6070636179228149634998149421465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-1923978848735821314053248766485737 : Int) * (6070636179228149634998149421465600000000000000 : Int) = (-4288892455290762590617346956140665694285093 : Int) * 500000000000 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo)))) = N3.frac (-4288892455290762590617346956140665694285093) (6070636179228149634998149421465600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (6070636179228149634998149421465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-1923978848058358801914481387374741 : Int) * (6070636179228149634998149421465600000000000000 : Int) = (-4288892453780577663707454117774787556620449 : Int) * 500000000000 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi)))) = N3.frac (-4288892453780577663707454117774787556620449) (6070636179228149634998149421465600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (1517659044807037408749537355366400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (6070636179228149634998149421465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (6070636179228149634998149421465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-1089332528652212072123286436790925338012806417 : Int) * 6070636179228149634998149421465600000000000000 + (-4288892455290762590617346956140665694285093 : Int) * 1517659044807037408749537355366400000000000000) * (6070636179228149634998149421465600000000000000 : Int) = (-4361619007064139051083763094119842017745510761 : Int) * 1517659044807037408749537355366400000000000000 * 6070636179228149634998149421465600000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo))))) = N3.frac (-4361619007064139051083763094119842017745510761) (6070636179228149634998149421465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (758829522403518704374768677683200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (6070636179228149634998149421465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (6070636179228149634998149421465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-544666264318692162306869848738398341086111289 : Int) * 6070636179228149634998149421465600000000000000 + (-4288892453780577663707454117774787556620449 : Int) * 758829522403518704374768677683200000000000000) * (6070636179228149634998149421465600000000000000 : Int) = (-4361619007003317876118666244024961516245510761 : Int) * 758829522403518704374768677683200000000000000 * 6070636179228149634998149421465600000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi))))) = N3.frac (-4361619007003317876118666244024961516245510761) (6070636179228149634998149421465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-26255868044802349635694340365599099 : Int) * 12141272358456299269996298842931200 - (-24921906428423022584641709888697207 : Int) * 12141272358456299269996298842931200) * (3035318089614074817499074710732800 : Int) = (-333490404094831762763157619225473 : Int) * 12141272358456299269996298842931200 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo))) = N3.frac (-333490404094831762763157619225473) (3035318089614074817499074710732800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (2428254471691259853999259768586240 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (758829522403518704374768677683200 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-26255868044774213695584136576043601 : Int) * 2428254471691259853999259768586240 - (-4984381285756868518192534059650541 : Int) * 12141272358456299269996298842931200) * (758829522403518704374768677683200 : Int) = (-83372600999366944038841642361931 : Int) * 12141272358456299269996298842931200 * 2428254471691259853999259768586240 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi))) = N3.frac (-83372600999366944038841642361931) (758829522403518704374768677683200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-333490404094831762763157619225473 : Int) * (1 : Int) = (0 : Int) * 1 * 3035318089614074817499074710732800 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (758829522403518704374768677683200 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-83372600999366944038841642361931 : Int) * (1 : Int) = (0 : Int) * 1 * 758829522403518704374768677683200 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (6070636179228149634998149421465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (6070636179228149634998149421465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-4361619007064139051083763094119842017745510761 : Int) * 1 + (0 : Int) * 6070636179228149634998149421465600000000000000) * (6070636179228149634998149421465600000000000000 : Int) = (-4361619007064139051083763094119842017745510761 : Int) * 6070636179228149634998149421465600000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo))))) = N3.frac (-4361619007064139051083763094119842017745510761) (6070636179228149634998149421465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (6070636179228149634998149421465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (6070636179228149634998149421465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-4361619007003317876118666244024961516245510761 : Int) * 1 + (0 : Int) * 6070636179228149634998149421465600000000000000) * (6070636179228149634998149421465600000000000000 : Int) = (-4361619007003317876118666244024961516245510761 : Int) * 6070636179228149634998149421465600000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi))))) = N3.frac (-4361619007003317876118666244024961516245510761) (6070636179228149634998149421465600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (3035318089614074817499074710732800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((3663725610639717470989685048012901 : Int) * 12141272358456299269996298842931200 - (16716546877435526190656507746169151 : Int) * 3035318089614074817499074710732800) * (12141272358456299269996298842931200 : Int) = (-2061644434876656306697767554117547 : Int) * 3035318089614074817499074710732800 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))) = N3.frac (-2061644434876656306697767554117547) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (466972013786780741153703801651200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((563650093945654070156497845446427 : Int) * 12141272358456299269996298842931200 - (16716546877407390250546303956613653 : Int) * 466972013786780741153703801651200) * (12141272358456299269996298842931200 : Int) = (-2061644434820384426477359975006551 : Int) * 466972013786780741153703801651200 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))) = N3.frac (-2061644434820384426477359975006551) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((9077034183454085384174046596669883 : Int) * 1517659044807037408749537355366400 - (1999061776589355810638719134545133 : Int) * 12141272358456299269996298842931200) * (12141272358456299269996298842931200 : Int) = (-6915460029260761100935706479691181 : Int) * 12141272358456299269996298842931200 * 1517659044807037408749537355366400 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.lo))) = N3.frac (-6915460029260761100935706479691181) (12141272358456299269996298842931200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (2428254471691259853999259768586240 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((9077034183484103720138548446225381 : Int) * 6070636179228149634998149421465600 - (7996247106343355272499774643402783 : Int) * 12141272358456299269996298842931200) * (2428254471691259853999259768586240 : Int) = (-1383092005840521364972200168116037 : Int) * 12141272358456299269996298842931200 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.hi))) = N3.frac (-1383092005840521364972200168116037) (2428254471691259853999259768586240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-2061644434876656306697767554117547 : Int) * 12141272358456299269996298842931200 + (-6915460029260761100935706479691181 : Int) * 12141272358456299269996298842931200) * (1517659044807037408749537355366400 : Int) = (-1122138058017177175954184254226091 : Int) * 12141272358456299269996298842931200 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.lo)))) = N3.frac (-1122138058017177175954184254226091) (1517659044807037408749537355366400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (2428254471691259853999259768586240 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (58371501723347592644212975206400 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-2061644434820384426477359975006551 : Int) * 2428254471691259853999259768586240 + (-1383092005840521364972200168116037 : Int) * 12141272358456299269996298842931200) * (58371501723347592644212975206400 : Int) = (-43159156077033611785280580844167 : Int) * 12141272358456299269996298842931200 * 2428254471691259853999259768586240 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.hi)))) = N3.frac (-43159156077033611785280580844167) (58371501723347592644212975206400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (18091905651176421746606080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-18823958542980600000 : Int) * (157148464642155793327314923 : Int) * (18091905651176421746606080000000000000000 : Int) = (-14790780917584966517632971588333436397469 : Int) * 55212114413990544881 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G034082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-14790780917584966517632971588333436397469) (18091905651176421746606080000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (144735245209411373972848640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-18823958542980600000 : Int) * (1257187716482548928405104471 : Int) * (144735245209411373972848640000000000000000 : Int) = (-118326247279059746847835001112384433631313 : Int) * 55212114413990544881 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G034082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-118326247279059746847835001112384433631313) (144735245209411373972848640000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (933944027573561482307407603302400 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (1214127235845629926999629884293120 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-721394093766729546630411570809373 : Int) * 12141272358456299269996298842931200 - (9077034183484103720138548446225381 : Int) * 933944027573561482307407603302400) * (1214127235845629926999629884293120 : Int) = (-1845515740245158782633389886674723 : Int) * 933944027573561482307407603302400 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo))) = N3.frac (-1845515740245158782633389886674723) (1214127235845629926999629884293120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (12141272358456299269996298842931200 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-9378123218939348166085146630966351 : Int) * 12141272358456299269996298842931200 - (9077034183454085384174046596669883 : Int) * 12141272358456299269996298842931200) * (6070636179228149634998149421465600 : Int) = (-9227578701196716775129596613818117 : Int) * 12141272358456299269996298842931200 * 12141272358456299269996298842931200 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi))) = N3.frac (-9227578701196716775129596613818117) (6070636179228149634998149421465600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (18091905651176421746606080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (1214127235845629926999629884293120 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (37052222773609311737049251840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-14790780917584966517632971588333436397469 : Int) * 1214127235845629926999629884293120 + (-1845515740245158782633389886674723 : Int) * 18091905651176421746606080000000000000000) * (37052222773609311737049251840000000000000000 : Int) = (-86612190103062851230156694913087633357250887 : Int) * 18091905651176421746606080000000000000000 * 1214127235845629926999629884293120 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)))) = N3.frac (-86612190103062851230156694913087633357250887) (37052222773609311737049251840000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (144735245209411373972848640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (6070636179228149634998149421465600 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (37052222773609311737049251840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-118326247279059746847835001112384433631313 : Int) * 6070636179228149634998149421465600 + (-9227578701196716775129596613818117 : Int) * 144735245209411373972848640000000000000000) * (37052222773609311737049251840000000000000000 : Int) = (-86612190087110662228748864617156383027194253 : Int) * 144735245209411373972848640000000000000000 * 6070636179228149634998149421465600 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)))) = N3.frac (-86612190087110662228748864617156383027194253) (37052222773609311737049251840000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (37052222773609311737049251840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (37052222773609311737049251840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-86612190103062851230156694913087633357250887 : Int) * 1 + (0 : Int) * 37052222773609311737049251840000000000000000) * (37052222773609311737049251840000000000000000 : Int) = (-86612190103062851230156694913087633357250887 : Int) * 37052222773609311737049251840000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)))) + (0 : Rat)) = N3.frac (-86612190103062851230156694913087633357250887) (37052222773609311737049251840000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (37052222773609311737049251840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (37052222773609311737049251840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-86612190087110662228748864617156383027194253 : Int) * 1 + (0 : Int) * 37052222773609311737049251840000000000000000) * (37052222773609311737049251840000000000000000 : Int) = (-86612190087110662228748864617156383027194253 : Int) * 37052222773609311737049251840000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)))) + (0 : Rat)) = N3.frac (-86612190087110662228748864617156383027194253) (37052222773609311737049251840000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (1517659044807037408749537355366400 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (37052222773609311737049251840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (37052222773609311737049251840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-1122138058017177175954184254226091 : Int) * 37052222773609311737049251840000000000000000 - (-86612190087110662228748864617156383027194253 : Int) * 1517659044807037408749537355366400) * (37052222773609311737049251840000000000000000 : Int) = (59216241405050672581429913097964708222506753 : Int) * 1517659044807037408749537355366400 * 37052222773609311737049251840000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.lo)))) - (((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)))) + (0 : Rat))) = N3.frac (59216241405050672581429913097964708222506753) (37052222773609311737049251840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (58371501723347592644212975206400 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (37052222773609311737049251840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (37052222773609311737049251840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-43159156077033611785280580844167 : Int) * 37052222773609311737049251840000000000000000 - (-86612190103062851230156694913087633357250887 : Int) * 58371501723347592644212975206400) * (37052222773609311737049251840000000000000000 : Int) = (59216241421352062499265701213176939997875887 : Int) * 58371501723347592644212975206400 * 37052222773609311737049251840000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.hi)))) - (((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)))) + (0 : Rat))) = N3.frac (59216241421352062499265701213176939997875887) (37052222773609311737049251840000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (189707380600879676093692169420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-891200663070152064474913667287122770457751 : Int) * (189707380600879676093692169420800000000000000 : Int) = (-891200663070152064474913667287122770457751 : Int) * 1 * 379414761201759352187384338841600000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo)))))) = N3.frac (-891200663070152064474913667287122770457751) (189707380600879676093692169420800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (379414761201759352187384338841600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (189707380600879676093692169420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-891200652810794805040866245508815817543367 : Int) * (189707380600879676093692169420800000000000000 : Int) = (-891200652810794805040866245508815817543367 : Int) * 1 * 379414761201759352187384338841600000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi)))))) = N3.frac (-891200652810794805040866245508815817543367) (189707380600879676093692169420800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (37052222773609311737049251840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (189707380600879676093692169420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (4742684515021991902342304235520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((59216241405050672581429913097964708222506753 : Int) * 189707380600879676093692169420800000000000000 - (-891200652810794805040866245508815817543367 : Int) * 37052222773609311737049251840000000000000000) * (4742684515021991902342304235520000000000000000 : Int) = (7601958916166755960549050532677203047919448559 : Int) * 37052222773609311737049251840000000000000000 * 189707380600879676093692169420800000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.lo)))) - (((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))))))) = N3.frac (7601958916166755960549050532677203047919448559) (4742684515021991902342304235520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (37052222773609311737049251840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (189707380600879676093692169420800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (4742684515021991902342304235520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((59216241421352062499265701213176939997875887 : Int) * 189707380600879676093692169420800000000000000 - (-891200663070152064474913667287122770457751 : Int) * 37052222773609311737049251840000000000000000) * (4742684515021991902342304235520000000000000000 : Int) = (7601958918509817801517882596968826388989557311 : Int) * 37052222773609311737049251840000000000000000 * 189707380600879676093692169420800000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.hi)))) - (((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))))))) = N3.frac (7601958918509817801517882596968826388989557311) (4742684515021991902342304235520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (4742684515021991902342304235520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (6070636179228149634998149421465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (11674300344669518528842595041280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((7601958916166755960549050532677203047919448559 : Int) * 6070636179228149634998149421465600000000000000 - (-4361619007003317876118666244024961516245510761 : Int) * 4742684515021991902342304235520000000000000000) * (11674300344669518528842595041280000000000000000 : Int) = (27100243114801472126195097934330348879966163301 : Int) * 4742684515021991902342304235520000000000000000 * 6070636179228149634998149421465600000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.lo)))) - (((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi)))))) = N3.frac (27100243114801472126195097934330348879966163301) (11674300344669518528842595041280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (4742684515021991902342304235520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (6070636179228149634998149421465600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (11674300344669518528842595041280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((7601958918509817801517882596968826388989557311 : Int) * 6070636179228149634998149421465600000000000000 - (-4361619007064139051083763094119842017745510761 : Int) * 4742684515021991902342304235520000000000000000) * (11674300344669518528842595041280000000000000000 : Int) = (27100243120685972763512793881230653453177200229 : Int) * 4742684515021991902342304235520000000000000000 * 6070636179228149634998149421465600000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.hi)))) - (((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo)))))) = N3.frac (27100243120685972763512793881230653453177200229) (11674300344669518528842595041280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (41182630179 : Int) * (549755813888 : Int) = (41182630179 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G034082FS48.d.lo) = N3.frac (41182630179) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (41182631019 : Int) * (549755813888 : Int) = (41182631019 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G034082FS48.d.hi) = N3.frac (41182631019) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (11674300344669518528842595041280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (11674300344669518528842595041280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((27100243114801472126195097934330348879966163301 : Int) * 549755813888 - (41182631019 : Int) * 11674300344669518528842595041280000000000000000) * (11674300344669518528842595041280000000000000000 : Int) = (26225712293382170579583950909815348879966163301 : Int) * 11674300344669518528842595041280000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.lo)))) - (((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G034082FS48.d.hi)) = N3.frac (26225712293382170579583950909815348879966163301) (11674300344669518528842595041280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (11674300344669518528842595041280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (11674300344669518528842595041280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((27100243120685972763512793881230653453177200229 : Int) * 549755813888 - (41182630179 : Int) * 11674300344669518528842595041280000000000000000) * (11674300344669518528842595041280000000000000000 : Int) = (26225712317104431258344745972115653453177200229 : Int) * 11674300344669518528842595041280000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.hi)))) - (((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G034082FS48.d.lo)) = N3.frac (26225712317104431258344745972115653453177200229) (11674300344669518528842595041280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G034082D.lo = N3.frac (26225712293382170579583950909815348879966163301) (11674300344669518528842595041280000000000000000) := by simp only [q11EdgeS005G034082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G034082D.hi = N3.frac (26225712317104431258344745972115653453177200229) (11674300344669518528842595041280000000000000000) := by simp only [q11EdgeS005G034082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (11674300344669518528842595041280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (11674300344669518528842595041280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (26225712293382170579583950909815348879966163301 : Int) * 11674300344669518528842595041280000000000000000 = (26225712293382170579583950909815348879966163301 : Int) * 11674300344669518528842595041280000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.lo)))) - (((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G034082FS48.d.hi)) = q11EdgeS005G034082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (11674300344669518528842595041280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (11674300344669518528842595041280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (26225712317104431258344745972115653453177200229 : Int) * 11674300344669518528842595041280000000000000000 = (26225712317104431258344745972115653453177200229 : Int) * 11674300344669518528842595041280000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E2.l.hi) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E2.a.hi)))) - (((q11EdgeS005G034082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * q11EdgeS005G034082E0.l.lo) + (q11EdgeS005G034082Yp * q11EdgeS005G034082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 0 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 5 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 6 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 7 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082PE.getD 8 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 0 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 1 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 2 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 4 dflt).l.hi) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G034082Xp * (q11EdgeS005G034082FE.getD 3 dflt).l.lo) + (q11EdgeS005G034082Yp * (q11EdgeS005G034082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G034082FS48.d.lo)) = q11EdgeS005G034082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G034082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G034082C q11LiteralS005G034082S = q11EdgeS005G034082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G034082C q11LiteralS005G034082S q11EdgeS005G034082X q11EdgeS005G034082Y q11EdgeS005G034082PE q11EdgeS005G034082FE q11EdgeS005G034082E0 q11EdgeS005G034082E2 q11LiteralS005G034082FS48 q11EdgeS005G034082W
    q11EdgeS005G034082X_exact q11EdgeS005G034082Y_exact q11EdgeS005G034082PE_exact q11EdgeS005G034082FE_exact q11EdgeS005G034082E0_exact q11EdgeS005G034082E2_exact q11LiteralS005G034082FS48_exact q11EdgeS005G034082WCore_exact
theorem q11EdgeS005G034082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G034082C q11LiteralS005G034082S = (q11EdgeS005G034082W, q11EdgeS005G034082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G034082C q11LiteralS005G034082S q11EdgeS005G034082X q11EdgeS005G034082Y q11EdgeS005G034082Xp q11EdgeS005G034082Yp q11EdgeS005G034082PE q11EdgeS005G034082FE q11EdgeS005G034082E0 q11EdgeS005G034082E2 q11LiteralS005G034082FS48 q11EdgeS005G034082W q11EdgeS005G034082D
    q11EdgeS005G034082X_exact q11EdgeS005G034082Y_exact q11EdgeS005G034082Xp_exact q11EdgeS005G034082Yp_exact q11EdgeS005G034082PE_exact q11EdgeS005G034082FE_exact q11EdgeS005G034082E0_exact q11EdgeS005G034082E2_exact q11LiteralS005G034082FS48_exact q11EdgeS005G034082WCore_exact q11EdgeS005G034082DCore_exact
def q11EdgeS005G034082TAtanMagnitude : Rat := ((7362887641 : Rat) / 1000000000)
def q11EdgeS005G034082TAtanReduced : Rat := ((1000000000 : Rat) / 7362887641)
def q11EdgeS005G034082TAtanRatio : Rat := ((-3362887641 : Rat) / 30451550564)
def q11EdgeS005G034082TAtanDown : Rat := ((-121423507037 : Rat) / 1099511627776)
def q11EdgeS005G034082TAtanUp : Rat := ((-30355876759 : Rat) / 274877906944)
def q11EdgeS005G034082TAtanIndex : Nat := 1
theorem q11EdgeS005G034082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G034082T = q11EdgeS005G034082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G034082T = N3.frac (7362887641) (1000000000) := by simp only [q11LiteralS005G034082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (7362887641 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G034082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G034082TAtanMagnitude = N3.frac (7362887641) (1000000000) := by simp only [q11EdgeS005G034082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7362887641 : Int) * 1000000000 = (7362887641 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G034082T = q11EdgeS005G034082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G034082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082TAtanMagnitude = q11EdgeS005G034082TAtanReduced := by
  have hBridge1 : q11EdgeS005G034082TAtanMagnitude = N3.frac (7362887641) (1000000000) := by simp only [q11EdgeS005G034082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G034082TAtanReduced = N3.frac (1000000000) (7362887641) := by simp only [q11EdgeS005G034082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 1000000000 < (7362887641 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G034082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7362887641 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7362887641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1000000000 * (7362887641 : Int) = (1000000000 : Int) * 1 * (7362887641 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G034082TAtanMagnitude) = N3.frac (1000000000) (7362887641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G034082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G034082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G034082TAtanMagnitude) = N3.frac (1000000000) (7362887641) := hBridge14.trans hBridge13
  have hInt16 : (7362887641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7362887641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000000000 : Int) * 7362887641 = (1000000000 : Int) * 7362887641 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G034082TAtanMagnitude) = q11EdgeS005G034082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G034082TAtanIndex_exact : atIdx q11EdgeS005G034082TAtanReduced = q11EdgeS005G034082TAtanIndex := by
  have hBridge1 : q11EdgeS005G034082TAtanReduced = N3.frac (1000000000) (7362887641) := by simp only [q11EdgeS005G034082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (7362887641 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 7362887641 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G034082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (7362887641 : Int) := by decide +kernel
  have hInt31 : 0 < (8 : Int) := by decide +kernel
  have hInt32 : (1000000000 : Int) * 8 < (3 : Int) * 7362887641 := by decide +kernel
  have hBridge33 : q11EdgeS005G034082TAtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge17] using N3.lt hInt30 hInt31 hInt32
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_pos hBridge33, q11EdgeS005G034082TAtanIndex]
theorem q11EdgeS005G034082TAtanRatio_exact : (q11EdgeS005G034082TAtanReduced - (q11EdgeS005G034082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082TAtanReduced * ((q11EdgeS005G034082TAtanIndex : Rat) / 4)) = q11EdgeS005G034082TAtanRatio := by
  have hBridge1 : q11EdgeS005G034082TAtanReduced = N3.frac (1000000000) (7362887641) := by simp only [q11EdgeS005G034082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G034082TAtanRatio = N3.frac (-3362887641) (30451550564) := by simp only [q11EdgeS005G034082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge5 : (q11EdgeS005G034082TAtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G034082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G034082TAtanIndex : Rat) = N3.frac (1) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G034082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (7362887641 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (29451550564 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((1000000000 : Int) * 4 - (1 : Int) * 7362887641) * (29451550564 : Int) = (-3362887641 : Int) * 7362887641 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G034082TAtanReduced - ((q11EdgeS005G034082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-3362887641) (29451550564) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (7362887641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7362887641 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1000000000 : Int) * (1 : Int) * (7362887641 : Int) = (250000000 : Int) * 7362887641 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G034082TAtanReduced * ((q11EdgeS005G034082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (250000000) (7362887641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7362887641 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7362887641 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7362887641 + (250000000 : Int) * 1) * (7362887641 : Int) = (7612887641 : Int) * 1 * 7362887641 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G034082TAtanReduced * ((q11EdgeS005G034082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (7612887641) (7362887641) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29451550564 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7362887641 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30451550564 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (7612887641 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-3362887641 : Int) * 7362887641 * (30451550564 : Int) = (-3362887641 : Int) * 29451550564 * (7612887641 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G034082TAtanReduced - ((q11EdgeS005G034082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082TAtanReduced * ((q11EdgeS005G034082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3362887641) (30451550564) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (30451550564 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (30451550564 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-3362887641 : Int) * 30451550564 = (-3362887641 : Int) * 30451550564 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082TAtanReduced - ((q11EdgeS005G034082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082TAtanReduced * ((q11EdgeS005G034082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082TAtanDown_exact : rdn q11EdgeS005G034082TAtanRatio = q11EdgeS005G034082TAtanDown := by
  have hBridge1 : q11EdgeS005G034082TAtanRatio = N3.frac (-3362887641) (30451550564) := by simp only [q11EdgeS005G034082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (30451550564 : Nat) := by decide +kernel
  have hInt3 : (-121423507037 : Int) * 30451550564 ≤ (-3362887641 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3362887641 : Int) * 1099511627776 < ((-121423507037 : Int)+1) * 30451550564 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G034082TAtanRatio * (1099511627776 : Rat)⌋ = (-121423507037 : Int) := N3.floor_mul (-121423507037 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G034082TAtanRatio) = N3.frac (-121423507037) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-121423507037 : Int) * 1099511627776 = (-121423507037 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G034082TAtanRatio) = q11EdgeS005G034082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G034082TAtanUp_exact : rup q11EdgeS005G034082TAtanRatio = q11EdgeS005G034082TAtanUp := by
  have hBridge1 : q11EdgeS005G034082TAtanRatio = N3.frac (-3362887641) (30451550564) := by simp only [q11EdgeS005G034082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G034082TAtanRatio) = N3.frac (3362887641) (30451550564) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3362887641) (30451550564))
  have hInt3 : 0 < (30451550564 : Nat) := by decide +kernel
  have hInt4 : (121423507036 : Int) * 30451550564 ≤ (3362887641 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (3362887641 : Int) * 1099511627776 < ((121423507036 : Int)+1) * 30451550564 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G034082TAtanRatio) * (1099511627776 : Rat)⌋ = (121423507036 : Int) := N3.floor_mul (121423507036 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G034082TAtanRatio) = N3.frac (-121423507036) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082TAtanUp = N3.frac (-30355876759) (274877906944) := by simp only [q11EdgeS005G034082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-121423507036 : Int) * 274877906944 = (-30355876759 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G034082TAtanRatio) = q11EdgeS005G034082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G034082TAtanH0 : Rat := ((1273055157605337124125653536189252223782249657317053828727709073630275130624099784630087983529152722734795605557097295275659 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G034082TAtanH1 : Rat := ((349881184674150220894802790466694100508387777770723984187660716083836971896396689210842185733461069 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G034082TAtanH2 : Rat := ((173408424700930761560577589074688641783986826936348213298755877195090344859 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G034082TAtanH3 : Rat := ((143329908691264322677249264466798561049092861652079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G034082TAtanH4 : Rat := ((13165491003210441425093615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G034082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082TAtanP1 : Rat := ((14743668061164388519369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G034082TAtanP2 : Rat := ((217375747897798879246258633932318332088158161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G034082TAtanP3 : Rat := ((3204915871552499305488307346946852708057935307421743783065083920409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G034082TAtanP4 : Rat := ((47252215774127413869879362588312581796571735829050352071960238778952989239186765350901921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G034082TAtanP5 : Rat := ((696670984528250463805882079820365046961106897663791161417297141221640531460586380299080612340940379521927807849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G034082TAtanP6 : Rat := ((10271485743729116227057162724876805239975916959855449778598582988164726382309855078375118509873338129517366527741761051189805046727281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G034082TAtanH6_exact : hsum (-q11EdgeS005G034082TAtanDown ^ 2) 6 0 = q11EdgeS005G034082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G034082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G034082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G034082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G034082TAtanH5_exact : hsum (-q11EdgeS005G034082TAtanDown ^ 2) 5 1 = q11EdgeS005G034082TAtanH5 := by
  have hBridge1 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121423507037 : Int) * (-121423507037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082TAtanDown ^ 2) = (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) := pow_two q11EdgeS005G034082TAtanDown
  have hBridge8 : (q11EdgeS005G034082TAtanDown ^ 2) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082TAtanDown ^ 2)) = N3.frac (-14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-14743668061164388519369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH6)) = q11EdgeS005G034082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G034082TAtanDown ^ 2) 5 0 q11EdgeS005G034082TAtanH6 q11EdgeS005G034082TAtanH5
    q11EdgeS005G034082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_b1d5d62ee945c049 : q11EdgeS005G034082TAtanH4 = N3.frac (13165491003210441425093615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082TAtanH4_exact : hsum (-q11EdgeS005G034082TAtanDown ^ 2) 4 2 = q11EdgeS005G034082TAtanH4 := by
  have hBridge1 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121423507037 : Int) * (-121423507037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082TAtanDown ^ 2) = (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) := pow_two q11EdgeS005G034082TAtanDown
  have hBridge8 : (q11EdgeS005G034082TAtanDown ^ 2) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082TAtanDown ^ 2)) = N3.frac (-14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-14743668061164388519369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14743668061164388519369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH5) = N3.frac (-14743668061164388519369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14743668061164388519369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13165491003210441425093615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH5)) = N3.frac (13165491003210441425093615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082TAtanH4 = N3.frac (13165491003210441425093615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1d5d62ee945c049
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13165491003210441425093615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13165491003210441425093615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH5)) = q11EdgeS005G034082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G034082TAtanDown ^ 2) 4 1 q11EdgeS005G034082TAtanH5 q11EdgeS005G034082TAtanH4
    q11EdgeS005G034082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_32b0e1c310b2648e : q11EdgeS005G034082TAtanH3 = N3.frac (143329908691264322677249264466798561049092861652079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082TAtanH3_exact : hsum (-q11EdgeS005G034082TAtanDown ^ 2) 3 3 = q11EdgeS005G034082TAtanH3 := by
  have hBridge1 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121423507037 : Int) * (-121423507037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082TAtanDown ^ 2) = (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) := pow_two q11EdgeS005G034082TAtanDown
  have hBridge8 : (q11EdgeS005G034082TAtanDown ^ 2) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082TAtanDown ^ 2)) = N3.frac (-14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082TAtanH4 = N3.frac (13165491003210441425093615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1d5d62ee945c049
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-14743668061164388519369 : Int) * (13165491003210441425093615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-194107629213580889273647710301922556692065728935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH4) = N3.frac (-194107629213580889273647710301922556692065728935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-194107629213580889273647710301922556692065728935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143329908691264322677249264466798561049092861652079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH4)) = N3.frac (143329908691264322677249264466798561049092861652079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082TAtanH3 = N3.frac (143329908691264322677249264466798561049092861652079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32b0e1c310b2648e
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (143329908691264322677249264466798561049092861652079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143329908691264322677249264466798561049092861652079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH4)) = q11EdgeS005G034082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G034082TAtanDown ^ 2) 3 2 q11EdgeS005G034082TAtanH4 q11EdgeS005G034082TAtanH3
    q11EdgeS005G034082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_68880665e3a396f1 : q11EdgeS005G034082TAtanH2 = N3.frac (173408424700930761560577589074688641783986826936348213298755877195090344859) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082TAtanH2_exact : hsum (-q11EdgeS005G034082TAtanDown ^ 2) 2 4 = q11EdgeS005G034082TAtanH2 := by
  have hBridge1 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121423507037 : Int) * (-121423507037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082TAtanDown ^ 2) = (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) := pow_two q11EdgeS005G034082TAtanDown
  have hBridge8 : (q11EdgeS005G034082TAtanDown ^ 2) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082TAtanDown ^ 2)) = N3.frac (-14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082TAtanH3 = N3.frac (143329908691264322677249264466798561049092861652079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32b0e1c310b2648e
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-14743668061164388519369 : Int) * (143329908691264322677249264466798561049092861652079 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-301886942425857413633772699772058256586815770867612711056627346575802593 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH3) = N3.frac (-301886942425857413633772699772058256586815770867612711056627346575802593) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-301886942425857413633772699772058256586815770867612711056627346575802593 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173408424700930761560577589074688641783986826936348213298755877195090344859 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH3)) = N3.frac (173408424700930761560577589074688641783986826936348213298755877195090344859) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082TAtanH2 = N3.frac (173408424700930761560577589074688641783986826936348213298755877195090344859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_68880665e3a396f1
  have hInt23 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (173408424700930761560577589074688641783986826936348213298755877195090344859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173408424700930761560577589074688641783986826936348213298755877195090344859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH3)) = q11EdgeS005G034082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G034082TAtanDown ^ 2) 2 3 q11EdgeS005G034082TAtanH3 q11EdgeS005G034082TAtanH2
    q11EdgeS005G034082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_a54b3f77f7329af6 : q11EdgeS005G034082TAtanH1 = N3.frac (349881184674150220894802790466694100508387777770723984187660716083836971896396689210842185733461069) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082TAtanH1_exact : hsum (-q11EdgeS005G034082TAtanDown ^ 2) 1 5 = q11EdgeS005G034082TAtanH1 := by
  have hBridge1 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121423507037 : Int) * (-121423507037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082TAtanDown ^ 2) = (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) := pow_two q11EdgeS005G034082TAtanDown
  have hBridge8 : (q11EdgeS005G034082TAtanDown ^ 2) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082TAtanDown ^ 2)) = N3.frac (-14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082TAtanH2 = N3.frac (173408424700930761560577589074688641783986826936348213298755877195090344859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_68880665e3a396f1
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (-14743668061164388519369 : Int) * (173408424700930761560577589074688641783986826936348213298755877195090344859 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2556676252799942700375791051281998401058468418123722853601149206829282857409001542946558611073971 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH2) = N3.frac (-2556676252799942700375791051281998401058468418123722853601149206829282857409001542946558611073971) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2556676252799942700375791051281998401058468418123722853601149206829282857409001542946558611073971 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349881184674150220894802790466694100508387777770723984187660716083836971896396689210842185733461069 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH2)) = N3.frac (349881184674150220894802790466694100508387777770723984187660716083836971896396689210842185733461069) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082TAtanH1 = N3.frac (349881184674150220894802790466694100508387777770723984187660716083836971896396689210842185733461069) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a54b3f77f7329af6
  have hInt23 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (349881184674150220894802790466694100508387777770723984187660716083836971896396689210842185733461069 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349881184674150220894802790466694100508387777770723984187660716083836971896396689210842185733461069 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH2)) = q11EdgeS005G034082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G034082TAtanDown ^ 2) 1 4 q11EdgeS005G034082TAtanH2 q11EdgeS005G034082TAtanH1
    q11EdgeS005G034082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_1bf307059f483982 : q11EdgeS005G034082TAtanH0 = N3.frac (1273055157605337124125653536189252223782249657317053828727709073630275130624099784630087983529152722734795605557097295275659) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082TAtanH0_exact : hsum (-q11EdgeS005G034082TAtanDown ^ 2) 0 6 = q11EdgeS005G034082TAtanH0 := by
  have hBridge1 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121423507037 : Int) * (-121423507037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082TAtanDown ^ 2) = (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) := pow_two q11EdgeS005G034082TAtanDown
  have hBridge8 : (q11EdgeS005G034082TAtanDown ^ 2) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082TAtanDown ^ 2)) = N3.frac (-14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082TAtanH1 = N3.frac (349881184674150220894802790466694100508387777770723984187660716083836971896396689210842185733461069) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a54b3f77f7329af6
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (-14743668061164388519369 : Int) * (349881184674150220894802790466694100508387777770723984187660716083836971896396689210842185733461069 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5158532047682627754026453952238654010954710133411810123467307857345442274236606711586466344515503825976464569412713945461 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH1) = N3.frac (-5158532047682627754026453952238654010954710133411810123467307857345442274236606711586466344515503825976464569412713945461) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5158532047682627754026453952238654010954710133411810123467307857345442274236606711586466344515503825976464569412713945461 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1273055157605337124125653536189252223782249657317053828727709073630275130624099784630087983529152722734795605557097295275659 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH1)) = N3.frac (1273055157605337124125653536189252223782249657317053828727709073630275130624099784630087983529152722734795605557097295275659) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082TAtanH0 = N3.frac (1273055157605337124125653536189252223782249657317053828727709073630275130624099784630087983529152722734795605557097295275659) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bf307059f483982
  have hInt23 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (1273055157605337124125653536189252223782249657317053828727709073630275130624099784630087983529152722734795605557097295275659 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1273055157605337124125653536189252223782249657317053828727709073630275130624099784630087983529152722734795605557097295275659 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G034082TAtanDown ^ 2)) * q11EdgeS005G034082TAtanH1)) = q11EdgeS005G034082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G034082TAtanDown ^ 2) 0 5 q11EdgeS005G034082TAtanH1 q11EdgeS005G034082TAtanH0
    q11EdgeS005G034082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G034082TAtanP0_exact : (q11EdgeS005G034082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G034082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_604cc9142d838332 : q11EdgeS005G034082TAtanP1 = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082TAtanP1_exact : (q11EdgeS005G034082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082TAtanP1 := by
  have hBridge1 : q11EdgeS005G034082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-121423507037 : Int) * (-121423507037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G034082TAtanDown ^ 2) = (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) := pow_two q11EdgeS005G034082TAtanDown
  have hBridge9 : (q11EdgeS005G034082TAtanDown ^ 2) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (14743668061164388519369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G034082TAtanP0 * (q11EdgeS005G034082TAtanDown ^ 2)) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G034082TAtanP1 = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_604cc9142d838332
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14743668061164388519369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14743668061164388519369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082TAtanP0 * (q11EdgeS005G034082TAtanDown ^ 2)) = q11EdgeS005G034082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082TAtanDown ^ 2) 0 q11EdgeS005G034082TAtanP0 q11EdgeS005G034082TAtanP1 q11EdgeS005G034082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_b30639b7b90158a2 : q11EdgeS005G034082TAtanP2 = N3.frac (217375747897798879246258633932318332088158161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082TAtanP2_exact : (q11EdgeS005G034082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082TAtanP2 := by
  have hBridge1 : q11EdgeS005G034082TAtanP1 = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_604cc9142d838332
  have hBridge2 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-121423507037 : Int) * (-121423507037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G034082TAtanDown ^ 2) = (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) := pow_two q11EdgeS005G034082TAtanDown
  have hBridge9 : (q11EdgeS005G034082TAtanDown ^ 2) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (14743668061164388519369 : Int) * (14743668061164388519369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (217375747897798879246258633932318332088158161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G034082TAtanP1 * (q11EdgeS005G034082TAtanDown ^ 2)) = N3.frac (217375747897798879246258633932318332088158161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G034082TAtanP2 = N3.frac (217375747897798879246258633932318332088158161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b30639b7b90158a2
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217375747897798879246258633932318332088158161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (217375747897798879246258633932318332088158161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082TAtanP1 * (q11EdgeS005G034082TAtanDown ^ 2)) = q11EdgeS005G034082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082TAtanDown ^ 2) 1 q11EdgeS005G034082TAtanP1 q11EdgeS005G034082TAtanP2 q11EdgeS005G034082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_2a5edaf935ab0c50 : q11EdgeS005G034082TAtanP3 = N3.frac (3204915871552499305488307346946852708057935307421743783065083920409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082TAtanP3_exact : (q11EdgeS005G034082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082TAtanP3 := by
  have hBridge1 : q11EdgeS005G034082TAtanP2 = N3.frac (217375747897798879246258633932318332088158161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b30639b7b90158a2
  have hBridge2 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-121423507037 : Int) * (-121423507037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G034082TAtanDown ^ 2) = (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) := pow_two q11EdgeS005G034082TAtanDown
  have hBridge9 : (q11EdgeS005G034082TAtanDown ^ 2) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (217375747897798879246258633932318332088158161 : Int) * (14743668061164388519369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3204915871552499305488307346946852708057935307421743783065083920409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G034082TAtanP2 * (q11EdgeS005G034082TAtanDown ^ 2)) = N3.frac (3204915871552499305488307346946852708057935307421743783065083920409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G034082TAtanP3 = N3.frac (3204915871552499305488307346946852708057935307421743783065083920409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a5edaf935ab0c50
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3204915871552499305488307346946852708057935307421743783065083920409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3204915871552499305488307346946852708057935307421743783065083920409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082TAtanP2 * (q11EdgeS005G034082TAtanDown ^ 2)) = q11EdgeS005G034082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082TAtanDown ^ 2) 2 q11EdgeS005G034082TAtanP2 q11EdgeS005G034082TAtanP3 q11EdgeS005G034082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_4267e2b5e30e6284 : q11EdgeS005G034082TAtanP4 = N3.frac (47252215774127413869879362588312581796571735829050352071960238778952989239186765350901921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082TAtanP4_exact : (q11EdgeS005G034082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082TAtanP4 := by
  have hBridge1 : q11EdgeS005G034082TAtanP3 = N3.frac (3204915871552499305488307346946852708057935307421743783065083920409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a5edaf935ab0c50
  have hBridge2 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-121423507037 : Int) * (-121423507037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G034082TAtanDown ^ 2) = (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) := pow_two q11EdgeS005G034082TAtanDown
  have hBridge9 : (q11EdgeS005G034082TAtanDown ^ 2) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (3204915871552499305488307346946852708057935307421743783065083920409 : Int) * (14743668061164388519369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47252215774127413869879362588312581796571735829050352071960238778952989239186765350901921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G034082TAtanP3 * (q11EdgeS005G034082TAtanDown ^ 2)) = N3.frac (47252215774127413869879362588312581796571735829050352071960238778952989239186765350901921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G034082TAtanP4 = N3.frac (47252215774127413869879362588312581796571735829050352071960238778952989239186765350901921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4267e2b5e30e6284
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47252215774127413869879362588312581796571735829050352071960238778952989239186765350901921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47252215774127413869879362588312581796571735829050352071960238778952989239186765350901921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082TAtanP3 * (q11EdgeS005G034082TAtanDown ^ 2)) = q11EdgeS005G034082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082TAtanDown ^ 2) 3 q11EdgeS005G034082TAtanP3 q11EdgeS005G034082TAtanP4 q11EdgeS005G034082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_4d4f9906b8354219 : q11EdgeS005G034082TAtanP5 = N3.frac (696670984528250463805882079820365046961106897663791161417297141221640531460586380299080612340940379521927807849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082TAtanP5_exact : (q11EdgeS005G034082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082TAtanP5 := by
  have hBridge1 : q11EdgeS005G034082TAtanP4 = N3.frac (47252215774127413869879362588312581796571735829050352071960238778952989239186765350901921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4267e2b5e30e6284
  have hBridge2 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-121423507037 : Int) * (-121423507037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G034082TAtanDown ^ 2) = (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) := pow_two q11EdgeS005G034082TAtanDown
  have hBridge9 : (q11EdgeS005G034082TAtanDown ^ 2) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (47252215774127413869879362588312581796571735829050352071960238778952989239186765350901921 : Int) * (14743668061164388519369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (696670984528250463805882079820365046961106897663791161417297141221640531460586380299080612340940379521927807849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G034082TAtanP4 * (q11EdgeS005G034082TAtanDown ^ 2)) = N3.frac (696670984528250463805882079820365046961106897663791161417297141221640531460586380299080612340940379521927807849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G034082TAtanP5 = N3.frac (696670984528250463805882079820365046961106897663791161417297141221640531460586380299080612340940379521927807849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d4f9906b8354219
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (696670984528250463805882079820365046961106897663791161417297141221640531460586380299080612340940379521927807849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (696670984528250463805882079820365046961106897663791161417297141221640531460586380299080612340940379521927807849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082TAtanP4 * (q11EdgeS005G034082TAtanDown ^ 2)) = q11EdgeS005G034082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082TAtanDown ^ 2) 4 q11EdgeS005G034082TAtanP4 q11EdgeS005G034082TAtanP5 q11EdgeS005G034082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_f1549ca865976385 : q11EdgeS005G034082TAtanP6 = N3.frac (10271485743729116227057162724876805239975916959855449778598582988164726382309855078375118509873338129517366527741761051189805046727281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082TAtanP6_exact : (q11EdgeS005G034082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082TAtanP6 := by
  have hBridge1 : q11EdgeS005G034082TAtanP5 = N3.frac (696670984528250463805882079820365046961106897663791161417297141221640531460586380299080612340940379521927807849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d4f9906b8354219
  have hBridge2 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-121423507037 : Int) * (-121423507037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14743668061164388519369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G034082TAtanDown ^ 2) = (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanDown) := pow_two q11EdgeS005G034082TAtanDown
  have hBridge9 : (q11EdgeS005G034082TAtanDown ^ 2) = N3.frac (14743668061164388519369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (696670984528250463805882079820365046961106897663791161417297141221640531460586380299080612340940379521927807849 : Int) * (14743668061164388519369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10271485743729116227057162724876805239975916959855449778598582988164726382309855078375118509873338129517366527741761051189805046727281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G034082TAtanP5 * (q11EdgeS005G034082TAtanDown ^ 2)) = N3.frac (10271485743729116227057162724876805239975916959855449778598582988164726382309855078375118509873338129517366527741761051189805046727281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G034082TAtanP6 = N3.frac (10271485743729116227057162724876805239975916959855449778598582988164726382309855078375118509873338129517366527741761051189805046727281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f1549ca865976385
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10271485743729116227057162724876805239975916959855449778598582988164726382309855078375118509873338129517366527741761051189805046727281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10271485743729116227057162724876805239975916959855449778598582988164726382309855078375118509873338129517366527741761051189805046727281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082TAtanP5 * (q11EdgeS005G034082TAtanDown ^ 2)) = q11EdgeS005G034082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082TAtanDown ^ 2) 5 q11EdgeS005G034082TAtanP5 q11EdgeS005G034082TAtanP6 q11EdgeS005G034082TAtanP5_exact hBridge19
def q11EdgeS005G034082TAtanSeries : QI := ⟨((-2429366276298499898770106465523109544071637812379198743872346939098509789314732811063299367460505026562186608338902210366504201097118951083402774462682191222819 : Rat) / (6435 * 2 ^ 520)), ((-2429366276277176719025553759366579278272872707674252363539879169248563593797416512263812571257011560713952816420404073016462939099856004727695745709596071307229 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G034082TAtanShifted : QI := ⟨((284347212916848815486483439067210389532043174547346630748161135931955310582688217586451203578627032031228500238091105656947190723455991673555535886719876001902263392096116557 : Rat) / (613689422607421875 * 2 ^ 520)), ((284347212918882352377345682633672976823252742222654395343726606246588524181585166511407121565368802064458563028595045992346834026475241177375565025844202375815447927318487219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G034082TAtanPositive : QI := ⟨((3024420355432617209047364121347098231309523374053335112925956583278071069273372212432679442391757962433638126399669681780543053896343629595067830971100789644682397748702371661 : Rat) / (613689422607421875 * 2 ^ 520)), ((3024420355434650745948758499194466655067500379578185677793779099375847843832431651334484670868431772847205110712232218741575675105543303627360016633161502270744666821443559603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G034082TAtanValue : QI := ⟨((1578685411421 : Rat) / 1099511627776), ((1578685411423 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5282575f13dc9313 : q11EdgeS005G034082TAtanSeries.lo = N3.frac (-2429366276298499898770106465523109544071637812379198743872346939098509789314732811063299367460505026562186608338902210366504201097118951083402774462682191222819) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_f18ac1c4d74e926a : q11EdgeS005G034082TAtanSeries.hi = N3.frac (-2429366276277176719025553759366579278272872707674252363539879169248563593797416512263812571257011560713952816420404073016462939099856004727695745709596071307229) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G034082TAtanSeries_exact : atser q11EdgeS005G034082TAtanRatio = q11EdgeS005G034082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G034082TAtanRatio q11EdgeS005G034082TAtanDown q11EdgeS005G034082TAtanUp q11EdgeS005G034082TAtanH0 q11EdgeS005G034082TAtanP6 q11EdgeS005G034082TAtanSeries
    q11EdgeS005G034082TAtanDown_exact q11EdgeS005G034082TAtanUp_exact q11EdgeS005G034082TAtanH0_exact q11EdgeS005G034082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G034082TAtanSeries.lo = N3.frac (-2429366276298499898770106465523109544071637812379198743872346939098509789314732811063299367460505026562186608338902210366504201097118951083402774462682191222819) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5282575f13dc9313
      have hBridge3 : q11EdgeS005G034082TAtanSeries.hi = N3.frac (-2429366276277176719025553759366579278272872707674252363539879169248563593797416512263812571257011560713952816420404073016462939099856004727695745709596071307229) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f18ac1c4d74e926a
      have hBridge4 : q11EdgeS005G034082TAtanDown = N3.frac (-121423507037) (1099511627776) := by simp only [q11EdgeS005G034082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G034082TAtanUp = N3.frac (-30355876759) (274877906944) := by simp only [q11EdgeS005G034082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G034082TAtanH0 = N3.frac (1273055157605337124125653536189252223782249657317053828727709073630275130624099784630087983529152722734795605557097295275659) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bf307059f483982
      have hBridge7 : q11EdgeS005G034082TAtanP6 = N3.frac (10271485743729116227057162724876805239975916959855449778598582988164726382309855078375118509873338129517366527741761051189805046727281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f1549ca865976385
      have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-121423507037 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
      have hBridge11 : q11EdgeS005G034082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G034082TAtanDown) = N3.frac (121423507037) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-121423507037) (1099511627776))
      have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt15 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt16 : (-121423507037 : Int) * (1273055157605337124125653536189252223782249657317053828727709073630275130624099784630087983529152722734795605557097295275659 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-154578821887980796360028634623699601558191890020928124112626775458834463459581474400821672709981215723636164096118879738197647441312383 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanH0) = N3.frac (-154578821887980796360028634623699601558191890020928124112626775458834463459581474400821672709981215723636164096118879738197647441312383) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (121423507037 : Int) * (10271485743729116227057162724876805239975916959855449778598582988164726382309855078375118509873338129517366527741761051189805046727281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1247199821484137522817866287925332856014294226685535852694465133461648141597580240423531388909314226348132371994959978717917810313948118323376397 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G034082TAtanDown) * q11EdgeS005G034082TAtanP6) = N3.frac (1247199821484137522817866287925332856014294226685535852694465133461648141597580240423531388909314226348132371994959978717917810313948118323376397) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (1247199821484137522817866287925332856014294226685535852694465133461648141597580240423531388909314226348132371994959978717917810313948118323376397 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1247199821484137522817866287925332856014294226685535852694465133461648141597580240423531388909314226348132371994959978717917810313948118323376397 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G034082TAtanDown) * q11EdgeS005G034082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (1247199821484137522817866287925332856014294226685535852694465133461648141597580240423531388909314226348132371994959978717917810313948118323376397) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt34 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt36 : ((-154578821887980796360028634623699601558191890020928124112626775458834463459581474400821672709981215723636164096118879738197647441312383 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1247199821484137522817866287925332856014294226685535852694465133461648141597580240423531388909314226348132371994959978717917810313948118323376397 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2429366276298499898770106465523109544071637812379198743872346939098509789314732811063299367460505026562186608338902210366504201097118951083402774462682191222819 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanH0) - (((-q11EdgeS005G034082TAtanDown) * q11EdgeS005G034082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-2429366276298499898770106465523109544071637812379198743872346939098509789314732811063299367460505026562186608338902210366504201097118951083402774462682191222819) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt39 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt41 : ((-154578821887980796360028634623699601558191890020928124112626775458834463459581474400821672709981215723636164096118879738197647441312383 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1247199821484137522817866287925332856014294226685535852694465133461648141597580240423531388909314226348132371994959978717917810313948118323376397 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2429366276297265170946837169375519856446591732851744592587928258604342268832605779403117763022485730487166387254817559318229190718188212451191965825542048589789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanH0) + (((-q11EdgeS005G034082TAtanDown) * q11EdgeS005G034082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-2429366276297265170946837169375519856446591732851744592587928258604342268832605779403117763022485730487166387254817559318229190718188212451191965825542048589789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-30355876759 : Int) * 1099511627776 - (-121423507037 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have hBridge47 : (q11EdgeS005G034082TAtanUp - q11EdgeS005G034082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt51 : ((-2429366276297265170946837169375519856446591732851744592587928258604342268832605779403117763022485730487166387254817559318229190718188212451191965825542048589789 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2429366276277176719025553759366579278272872707674252363539879169248563593797416512263812571257011560713952816420404073016462939099856004727695745709596071307229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanH0) + (((-q11EdgeS005G034082TAtanDown) * q11EdgeS005G034082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G034082TAtanUp - q11EdgeS005G034082TAtanDown)) = N3.frac (-2429366276277176719025553759366579278272872707674252363539879169248563593797416512263812571257011560713952816420404073016462939099856004727695745709596071307229) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt55 : (-2429366276298499898770106465523109544071637812379198743872346939098509789314732811063299367460505026562186608338902210366504201097118951083402774462682191222819 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2429366276298499898770106465523109544071637812379198743872346939098509789314732811063299367460505026562186608338902210366504201097118951083402774462682191222819 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanH0) - (((-q11EdgeS005G034082TAtanDown) * q11EdgeS005G034082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G034082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt59 : (-2429366276277176719025553759366579278272872707674252363539879169248563593797416512263812571257011560713952816420404073016462939099856004727695745709596071307229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2429366276277176719025553759366579278272872707674252363539879169248563593797416512263812571257011560713952816420404073016462939099856004727695745709596071307229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G034082TAtanDown * q11EdgeS005G034082TAtanH0) + (((-q11EdgeS005G034082TAtanDown) * q11EdgeS005G034082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G034082TAtanUp - q11EdgeS005G034082TAtanDown)) = q11EdgeS005G034082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_32274c3e4ec979dc : q11EdgeS005G034082TAtanShifted.lo = N3.frac (284347212916848815486483439067210389532043174547346630748161135931955310582688217586451203578627032031228500238091105656947190723455991673555535886719876001902263392096116557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_819843a56165ab00 : q11EdgeS005G034082TAtanShifted.hi = N3.frac (284347212918882352377345682633672976823252742222654395343726606246588524181585166511407121565368802064458563028595045992346834026475241177375565025844202375815447927318487219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G034082TAtanShifted_exact : atanS q11EdgeS005G034082TAtanReduced = q11EdgeS005G034082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G034082TAtanReduced q11EdgeS005G034082TAtanRatio q11EdgeS005G034082TAtanIndex q11EdgeS005G034082TAtanSeries q11EdgeS005G034082TAtanShifted
    q11EdgeS005G034082TAtanIndex_exact q11EdgeS005G034082TAtanRatio_exact q11EdgeS005G034082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G034082TAtanShifted.lo = N3.frac (284347212916848815486483439067210389532043174547346630748161135931955310582688217586451203578627032031228500238091105656947190723455991673555535886719876001902263392096116557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32274c3e4ec979dc
      have hBridge3 : q11EdgeS005G034082TAtanShifted.hi = N3.frac (284347212918882352377345682633672976823252742222654395343726606246588524181585166511407121565368802064458563028595045992346834026475241177375565025844202375815447927318487219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_819843a56165ab00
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
      have hBridge22 : q11EdgeS005G034082TAtanSeries.lo = N3.frac (-2429366276298499898770106465523109544071637812379198743872346939098509789314732811063299367460505026562186608338902210366504201097118951083402774462682191222819) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5282575f13dc9313
      have hBridge23 : q11EdgeS005G034082TAtanSeries.hi = N3.frac (-2429366276277176719025553759366579278272872707674252363539879169248563593797416512263812571257011560713952816420404073016462939099856004727695745709596071307229) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f18ac1c4d74e926a
      have hInt24 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt27 : ((61244665781716038543 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2429366276298499898770106465523109544071637812379198743872346939098509789314732811063299367460505026562186608338902210366504201097118951083402774462682191222819 : Int) * 250000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (284347212916848815486483439067210389532043174547346630748161135931955310582688217586451203578627032031228500238091105656947190723455991673555535886719876001902263392096116557 : Int) * 250000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G034082TAtanSeries.lo) = N3.frac (284347212916848815486483439067210389532043174547346630748161135931955310582688217586451203578627032031228500238091105656947190723455991673555535886719876001902263392096116557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt32 : ((122489331563432077087 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2429366276277176719025553759366579278272872707674252363539879169248563593797416512263812571257011560713952816420404073016462939099856004727695745709596071307229 : Int) * 500000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (284347212918882352377345682633672976823252742222654395343726606246588524181585166511407121565368802064458563028595045992346834026475241177375565025844202375815447927318487219 : Int) * 500000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G034082TAtanSeries.hi) = N3.frac (284347212918882352377345682633672976823252742222654395343726606246588524181585166511407121565368802064458563028595045992346834026475241177375565025844202375815447927318487219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt35 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt36 : (284347212916848815486483439067210389532043174547346630748161135931955310582688217586451203578627032031228500238091105656947190723455991673555535886719876001902263392096116557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (284347212916848815486483439067210389532043174547346630748161135931955310582688217586451203578627032031228500238091105656947190723455991673555535886719876001902263392096116557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((244978663126864154172 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G034082TAtanSeries.lo) = q11EdgeS005G034082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt39 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt40 : (284347212918882352377345682633672976823252742222654395343726606246588524181585166511407121565368802064458563028595045992346834026475241177375565025844202375815447927318487219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (284347212918882352377345682633672976823252742222654395343726606246588524181585166511407121565368802064458563028595045992346834026475241177375565025844202375815447927318487219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((244978663126864154174 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G034082TAtanSeries.hi) = q11EdgeS005G034082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G034082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_e47bfc9d760827db : q11EdgeS005G034082TAtanPositive.lo = N3.frac (3024420355432617209047364121347098231309523374053335112925956583278071069273372212432679442391757962433638126399669681780543053896343629595067830971100789644682397748702371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2eabe4a1a43df5b : q11EdgeS005G034082TAtanPositive.hi = N3.frac (3024420355434650745948758499194466655067500379578185677793779099375847843832431651334484670868431772847205110712232218741575675105543303627360016633161502270744666821443559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G034082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082TAtanPositive_exact : atanP q11EdgeS005G034082TAtanMagnitude = q11EdgeS005G034082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082TAtanMagnitude q11EdgeS005G034082TAtanReduced q11EdgeS005G034082TAtanShifted q11EdgeS005G034082TAtanPositive q11EdgeS005G034082TAtanReduced_exact q11EdgeS005G034082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G034082TAtanMagnitude = N3.frac (7362887641) (1000000000) := by simp only [q11EdgeS005G034082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082TAtanShifted.lo = N3.frac (284347212916848815486483439067210389532043174547346630748161135931955310582688217586451203578627032031228500238091105656947190723455991673555535886719876001902263392096116557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32274c3e4ec979dc
  have hBridge3 : q11EdgeS005G034082TAtanShifted.hi = N3.frac (284347212918882352377345682633672976823252742222654395343726606246588524181585166511407121565368802064458563028595045992346834026475241177375565025844202375815447927318487219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_819843a56165ab00
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1000000000 < (7362887641 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (284347212918882352377345682633672976823252742222654395343726606246588524181585166511407121565368802064458563028595045992346834026475241177375565025844202375815447927318487219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3024420355432617209047364121347098231309523374053335112925956583278071069273372212432679442391757962433638126399669681780543053896343629595067830971100789644682397748702371661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082TAtanShifted.hi) = N3.frac (3024420355432617209047364121347098231309523374053335112925956583278071069273372212432679442391757962433638126399669681780543053896343629595067830971100789644682397748702371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (284347212916848815486483439067210389532043174547346630748161135931955310582688217586451203578627032031228500238091105656947190723455991673555535886719876001902263392096116557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3024420355434650745948758499194466655067500379578185677793779099375847843832431651334484670868431772847205110712232218741575675105543303627360016633161502270744666821443559603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082TAtanShifted.lo) = N3.frac (3024420355434650745948758499194466655067500379578185677793779099375847843832431651334484670868431772847205110712232218741575675105543303627360016633161502270744666821443559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082TAtanPositive.lo = N3.frac (3024420355432617209047364121347098231309523374053335112925956583278071069273372212432679442391757962433638126399669681780543053896343629595067830971100789644682397748702371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e47bfc9d760827db
  have hBridge46 : q11EdgeS005G034082TAtanPositive.hi = N3.frac (3024420355434650745948758499194466655067500379578185677793779099375847843832431651334484670868431772847205110712232218741575675105543303627360016633161502270744666821443559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2eabe4a1a43df5b
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (3024420355432617209047364121347098231309523374053335112925956583278071069273372212432679442391757962433638126399669681780543053896343629595067830971100789644682397748702371661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3024420355432617209047364121347098231309523374053335112925956583278071069273372212432679442391757962433638126399669681780543053896343629595067830971100789644682397748702371661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082TAtanShifted.hi) = q11EdgeS005G034082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (3024420355434650745948758499194466655067500379578185677793779099375847843832431651334484670868431772847205110712232218741575675105543303627360016633161502270744666821443559603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3024420355434650745948758499194466655067500379578185677793779099375847843832431651334484670868431772847205110712232218741575675105543303627360016633161502270744666821443559603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082TAtanShifted.lo) = q11EdgeS005G034082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082TAtanValue_exact : atanI q11LiteralS005G034082T = q11EdgeS005G034082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G034082T q11EdgeS005G034082TAtanMagnitude q11EdgeS005G034082TAtanPositive q11EdgeS005G034082TAtanValue q11EdgeS005G034082TAtanMagnitude_exact q11EdgeS005G034082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G034082T = N3.frac (7362887641) (1000000000) := by simp only [q11LiteralS005G034082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082TAtanPositive.lo = N3.frac (3024420355432617209047364121347098231309523374053335112925956583278071069273372212432679442391757962433638126399669681780543053896343629595067830971100789644682397748702371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e47bfc9d760827db
  have hBridge3 : q11EdgeS005G034082TAtanPositive.hi = N3.frac (3024420355434650745948758499194466655067500379578185677793779099375847843832431651334484670868431772847205110712232218741575675105543303627360016633161502270744666821443559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2eabe4a1a43df5b
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (7362887641 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G034082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt10 : (1578685411421 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (3024420355432617209047364121347098231309523374053335112925956583278071069273372212432679442391757962433638126399669681780543053896343629595067830971100789644682397748702371661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1975746783797876258223337289995586210497076834612445019146724198471489592146184191840787800162506662666323085739553403831332653731884863887942395558876835210422456737842855936 rfl
  have hInt11 : (3024420355432617209047364121347098231309523374053335112925956583278071069273372212432679442391757962433638126399669681780543053896343629595067830971100789644682397748702371661 : Int) * 1099511627776 < ((1578685411421 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 130680072383291035130150279912973843954332322016267172885773796898372505840223884226596504249212662460272495496531501863098650855392386541874511944886620789577543262157144063 rfl
  have hBridge12 : (rdn q11EdgeS005G034082TAtanPositive.lo) = N3.frac (1578685411421) 1099511627776 := root129_rdn_cert (1578685411421 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : ((1578685411423 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (3024420355434650745948758499194466655067500379578185677793779099375847843832431651334484670868431772847205110712232218741575675105543303627360016633161502270744666821443559603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2105217396211404555964700204203674565452257474956345786444731173220055808620860703068613629760242013456818884324610125700056370598786259195307874075394448516188161206206332927 rfl
  have hInt15 : (3024420355434650745948758499194466655067500379578185677793779099375847843832431651334484670868431772847205110712232218741575675105543303627360016633161502270744666821443559603 : Int) * 1099511627776 ≤ (1578685411423 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1209459969762737388787365704885488999151681672366405587766822149806289365547372998770674651477311669776696911474779994374933988490991234509033428369007483811838793793667072 rfl
  have hBridge16 : (rup q11EdgeS005G034082TAtanPositive.hi) = N3.frac (1578685411423) 1099511627776 := root129_rup_cert (1578685411423 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G034082TAtanValue.lo = N3.frac (1578685411421) (1099511627776) := by simp only [q11EdgeS005G034082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G034082TAtanValue.hi = N3.frac (1578685411423) (1099511627776) := by simp only [q11EdgeS005G034082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1578685411421 : Int) * 1099511627776 = (1578685411421 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G034082TAtanPositive.lo) = q11EdgeS005G034082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1578685411423 : Int) * 1099511627776 = (1578685411423 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G034082TAtanPositive.hi) = q11EdgeS005G034082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G034082T : QI := ⟨((1578685411421 : Rat) / 549755813888), ((1578685411423 : Rat) / 549755813888)⟩
theorem q11EdgeS005G034082T_exact : smul 2 (atanI q11LiteralS005G034082T) = q11EdgeS005G034082T := by
  exact q11TFromAtan082_exact q11LiteralS005G034082T q11EdgeS005G034082TAtanValue q11EdgeS005G034082T q11EdgeS005G034082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G034082TAtanValue.lo = N3.frac (1578685411421) (1099511627776) := by simp only [q11EdgeS005G034082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G034082TAtanValue.hi = N3.frac (1578685411423) (1099511627776) := by simp only [q11EdgeS005G034082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G034082T.lo = N3.frac (1578685411421) (549755813888) := by simp only [q11EdgeS005G034082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G034082T.hi = N3.frac (1578685411423) (549755813888) := by simp only [q11EdgeS005G034082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1578685411421 : Int) * (549755813888 : Int) = (1578685411421 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G034082TAtanValue.lo) = N3.frac (1578685411421) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1578685411421 : Int) * 549755813888 = (1578685411421 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G034082TAtanValue.lo) = q11EdgeS005G034082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1578685411423 : Int) * (549755813888 : Int) = (1578685411423 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G034082TAtanValue.hi) = N3.frac (1578685411423) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1578685411423 : Int) * 549755813888 = (1578685411423 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G034082TAtanValue.hi) = q11EdgeS005G034082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
